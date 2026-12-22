//! HTTP on port 80, one request to a connection. smoltcp runs over the firmware's Simple Network Protocol.
use arest_host::{http, request::{Framed, HEAD_CAP}};
use smoltcp::iface::{Config, Interface, SocketSet};
use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::tcp;
use smoltcp::time::{Duration, Instant};
use smoltcp::wire::{EthernetAddress, HardwareAddress, IpCidr};
use uefi::proto::network::snp::{NetworkState, ReceiveFlags, SimpleNetwork};
use uefi::boot::ScopedProtocol;

/// How many connections are held at once, and how long one may take to send its request, or to take its answer.
const CONNECTIONS: usize = 8;
const PATIENCE: Duration = Duration::from_secs(30);

thread_local! {
    // frames sent, so the console says whether the guest answers at all
    static TX: std::cell::Cell<u64> = std::cell::Cell::new(0);
}

struct SnpDevice {
    snp: ScopedProtocol<SimpleNetwork>,
    // frames received, so the console says whether the network reaches the guest at all
    frames: u64,
}

struct SnpRx(Vec<u8>);
struct SnpTx<'a>(&'a SimpleNetwork);

impl RxToken for SnpRx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(mut self, f: F) -> R {
        f(&mut self.0)
    }
}

impl<'a> TxToken for SnpTx<'a> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut buf = vec![0u8; len];
        let r = f(&mut buf);
        // SNP transmit is async: fire, then reap the recycle
        // pointer so the firmware's queue never fills
        let sent = self.0.transmit(0, &buf, None, None, None);
        TX.with(|t| {
            let n = t.get() + 1;
            t.set(n);
            if n <= 3 || n % 100 == 0 {
                println!("wire: sent {} ({} bytes, ethertype {:02x}{:02x}){}", n, len,
                    buf.get(12).copied().unwrap_or(0), buf.get(13).copied().unwrap_or(0),
                    if sent.is_err() { " refused by the firmware" } else { "" });
            }
        });
        if sent.is_ok() {
            let mut spins = 0u32;
            loop {
                match self.0.get_recycled_transmit_buffer_status() {
                    Ok(Some(_)) => break,
                    Ok(None) if spins < 100_000 => spins += 1,
                    _ => break,
                }
            }
        }
        r
    }
}

impl Device for SnpDevice {
    type RxToken<'t> = SnpRx where Self: 't;
    type TxToken<'t> = SnpTx<'t> where Self: 't;

    fn receive(&mut self, _ts: Instant)
        -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
        let mut buf = vec![0u8; 1600];
        match self.snp.receive(&mut buf, None, None, None, None) {
            Ok(n) => {
                self.frames += 1;
                if self.frames <= 3 || self.frames % 100 == 0 {
                    println!("wire: frame {} ({} bytes, ethertype {:02x}{:02x})", self.frames, n,
                        buf.get(12).copied().unwrap_or(0), buf.get(13).copied().unwrap_or(0));
                }
                buf.truncate(n);
                Some((SnpRx(buf), SnpTx(&self.snp)))
            }
            Err(_) => None,
        }
    }

    fn transmit(&mut self, _ts: Instant) -> Option<Self::TxToken<'_>> {
        Some(SnpTx(&self.snp))
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = 1514;
        caps
    }
}

/// Serve the app whose database is db. A request says nothing of who sends it, so it is nobody's, and the app
/// decides what anyone may do.
pub fn serve(db: &str) -> ! {
    let handles = uefi::boot::find_handles::<SimpleNetwork>()
        .expect("SNP handles");
    // the raw SNP handle is the one whose state can start; MNP
    // children refuse — probe each until one initializes
    let mut dev = None;
    for h in handles {
        if let Ok(snp) =
            uefi::boot::open_protocol_exclusive::<SimpleNetwork>(h)
        {
            if snp.mode().state == NetworkState::STOPPED
                && snp.start().is_err()
            {
                continue;
            }
            if snp.mode().state == NetworkState::STARTED
                && snp.initialize(0, 0).is_err()
            {
                continue;
            }
            if snp.mode().state == NetworkState::INITIALIZED {
                dev = Some(SnpDevice { snp, frames: 0 });
                break;
            }
        }
    }
    let mut dev = match dev {
        Some(d) => d,
        None => {
            println!("wire: no initializable SNP; parking");
            loop {
                std::hint::spin_loop();
            }
        }
    };
    let mac = dev.snp.mode().current_address.0;
    let hw = EthernetAddress::from_bytes(&mac[..6]);
    println!("wire: SNP initialized, mac {}", hw);
    // which frames the network hands up after initialize is the firmware's choice (the UEFI specification sets
    // no default), so they are asked for: frames to this address, and broadcast, which ARP rides on
    let before = dev.snp.mode().receive_filter_setting;
    let asked = dev.snp.receive_filters(ReceiveFlags::UNICAST | ReceiveFlags::BROADCAST, ReceiveFlags::empty(), false, None);
    println!("wire: receive filters {:#x} -> {:#x}{}", before, dev.snp.mode().receive_filter_setting,
        if asked.is_err() { " (refused)" } else { "" });

    // firmware offers a clock of whole seconds and a delay: the processor's counter, held against the delay once
    let tick = || unsafe { core::arch::x86_64::_rdtsc() };
    let began = tick();
    uefi::boot::stall(50_000);
    let per_ms = ((tick() - began) / 50).max(1);
    let now = || Instant::from_millis(((tick() - began) / per_ms) as i64);
    let mut config = Config::new(HardwareAddress::Ethernet(hw));
    config.random_seed = std::hash::BuildHasher::hash_one(&std::hash::RandomState::new(), 0);
    let mut iface = Interface::new(
        config, &mut dev, now());
    iface.update_ip_addrs(|addrs| {
        addrs.push(IpCidr::new(
            smoltcp::wire::IpAddress::v4(10, 0, 2, 15), 24)).unwrap();
    });
    iface.routes_mut().add_default_ipv4_route(
        smoltcp::wire::Ipv4Address::new(10, 0, 2, 2)).unwrap();

    // One request is answered at a time, but a connection still closing, or slow to send, must not keep the next one
    // from being heard.
    let mut sockets = SocketSet::new(vec![]);
    let mut connections: Vec<_> = (0..CONNECTIONS).map(|_| {
        let rx = tcp::SocketBuffer::new(vec![0; HEAD_CAP]);
        let tx = tcp::SocketBuffer::new(vec![0; 65536]);
        let mut socket = tcp::Socket::new(rx, tx);
        socket.set_timeout(Some(PATIENCE));
        socket.set_keep_alive(Some(PATIENCE));
        (sockets.add(socket), Framed::new(), None::<(Vec<u8>, usize)>, now())
    }).collect();
    println!("wire: listening on 10.0.2.15:80");

    loop {
        iface.poll(now(), &mut dev, &mut sockets);
        for (h, request, pending, since) in &mut connections {
            let s = sockets.get_mut::<tcp::Socket>(*h);
            if !s.is_open() {
                request.reset();
                *pending = None;
                s.listen(80).ok();
            }
            if s.is_listening() {
                *since = now();
                continue;
            }
            // what the peer has not said, or taken, by now it is not waited for
            if now() - *since > PATIENCE {
                s.abort();
                continue;
            }
            if s.can_recv() {
                s.recv(|data| {
                    request.receive(data);
                    (data.len(), ())
                }).ok();
            }
            if let Some(framed) = request.claim(s.can_send()) {
                *pending = Some((http::respond(framed, db, "", None), 0));
                *since = now();
            }
            // can_send only guarantees room for one byte. Resume a short
            // write at its offset without running the application again.
            if let Some((http, offset)) = pending {
                if s.can_send() {
                    match s.send_slice(&http[*offset..]) {
                        Ok(n) => {
                            *offset += n;
                            if *offset == http.len() {
                                *pending = None;
                                s.close();
                            }
                        }
                        Err(_) => s.abort(),
                    }
                }
            }
        }
    }
}
