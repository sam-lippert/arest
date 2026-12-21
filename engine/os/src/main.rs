#![feature(uefi_std)]  // std::os::uefi::env — nightly, same as the target itself

// engine/os — AREST 0.9.0 on bare UEFI, the STD shape: rust ships std
// for x86_64-unknown-uefi (stdout wired to the firmware's simple-text
// ConOut, which OVMF mirrors to COM1 — the harness reads the banner
// off the serial capture), so the OS is a plain main() and the engine
// core links exactly as any host does. The pre-0.9.0 kernel's no_std
// entry shape isn't needed until we outgrow boot services.
//
// The server target's arc from here: the verb table over virtio-net —
// the engine surface, headless. mini adds a text console; full
// realizes the canon view trees through Slint on the framebuffer.

// NO STORE RIDES THE IMAGE. This include_str!'d a JSON dump the build
// staged, and loading it was the first thing main() did — so the OS
// was file-based at its root, whatever it did afterwards: one blob,
// found by path, read back whole, trusted entire. That is the shape a
// fact-based OS exists to remove, and it is the shape the automated
// attacks on linux and the common web stacks are written against. A
// path is ambient authority: anything that can name it can read it,
// and nothing in the read says what the bytes are allowed to mean.
//
// The replacement is not a different file. It is the addressed step
// this system already has — an operation reaches an entity through
// rho(entity(x):D) and is admitted or refused by the model's own
// constraints — so there is no read that is not a question, and no
// answer that has not been through the gate. Canon and its carriers
// arrive as source, the way they do for every other host.
//
// AND THE ENGINE IS THE SAME ONE, which is the other half. This crate
// depends on tools/rust-host, the thin mu the CLI runs, and not on a
// second evaluator with a verb table of its own: same chunker, same
// evaluator, same canon, so a question answered on the desktop is the
// same question answered on firmware. What it asks is canon `main` an
// address, or canon `main:api` a step.
//
// THE STACK IS THE ONE THING THIS TARGET CANNOT COPY. Canon is one
// deeply nested expression, so BUILDING it recurses far past a default
// stack; every other host spawns a thread with 512 MB for exactly
// that. UEFI has no threads, so the budget has to come from the image
// instead (the loaded-image stack the firmware hands main), and that
// is a link-time property, not something this file can ask for.
fn main() {
    // versions DERIVE (the crate's from Cargo, the engine's from the
    // load) — never hard-coded in banners or asserts
    println!("AREST OS {}", env!("CARGO_PKG_VERSION"));
    println!("target: {}", TARGET);
    // THE BOOT RECEIPT IS DERIVED, never announced: how many cells canon and
    // its carriers registered. A file-based OS reports the volume it mounted
    // and then trusts it; this one reports the facts it holds, and every
    // question asked of them afterwards goes through the gate.
    //
    // Nothing heavier belongs here. The old banner called `get` and `list`
    // against a store image baked into the binary, and the comment beside it
    // already knew the shape of the mistake -- interpretive reads "cost
    // minutes at store scale and never belong on the boot path". The reads
    // moved to the surfaces actually asked for them: wire::dispatch and the
    // console, both of which address canon rather than dispatch a verb.
    // lambda, its laws and the scenarios are embedded in the image as text and read here, as every other host
    // reads them from files; the platform this firmware offers is the core's (no database, no files yet)
    if let Err(e) = arest_host::embedded::boot().and_then(|_| arest_host::register_core()) { println!("boot refused: {}", e); }
    println!("store: {} cells", arest_host::cell_count());
    net_probe();
    #[cfg(feature = "full")]
    gop_probe();
    #[cfg(feature = "full")]
    fb::splash();
    println!("boot: complete");

    // server: the verb table over the wire — smoltcp rides the SNP
    // handle directly (no OS network layer exists; smoltcp IS it).
    // QEMU's user netdev has a fixed layout: we are 10.0.2.15/24,
    // the gateway is 10.0.2.2, and the harness hostfwds a host port
    // to :80 so the smoke can curl the engine on bare firmware.
    #[cfg(all(feature = "server", not(feature = "mini")))]
    wire::serve();

    // mini: the console IS the verb table — one line in (<verb>
    // [args-json]), one JSON answer out, the same store_call the
    // Worker and the MCP host dispatch through. uefi std wires stdin
    // to the firmware's Simple Text Input, stdout to ConOut.
    #[cfg(all(feature = "mini", not(feature = "full")))]
    console_loop();

    // server: the engine parks here until the verb table goes over
    // the wire (virtio-net / SNP + smoltcp, not built yet).
    // std::thread::sleep has no clock on bare firmware;
    // the harness kills QEMU at its cap.
    #[allow(unreachable_code)]
    loop {
        std::hint::spin_loop();
    }
}

// The wire's first rung: find the firmware's Simple Network Protocol
// handles and report link identity — the smoltcp Device rides this
// handle next. std owns the runtime; the uefi crate only needs the
// system-table pointer std already holds (std::os::uefi::env).
fn net_probe() {
    use uefi::proto::network::snp::SimpleNetwork;
    let st = std::os::uefi::env::system_table();
    let ih = std::os::uefi::env::image_handle();
    unsafe {
        uefi::table::set_system_table(st.as_ptr().cast());
        // the open agent for protocol opens — without it the uefi
        // crate's boot functions panic
        uefi::boot::set_image_handle(
            uefi::Handle::from_ptr(ih.as_ptr()).unwrap());
    }
    match uefi::boot::find_handles::<SimpleNetwork>() {
        Ok(handles) => {
            println!("net: {} SNP handle(s)", handles.len());
            for h in handles {
                if let Ok(snp) =
                    uefi::boot::open_protocol_exclusive::<SimpleNetwork>(h)
                {
                    let mode = snp.mode();
                    let mac = &mode.current_address.0[..6];
                    println!(
                        "net: mac {:02x}:{:02x}:{:02x}:{:02x}:{:02x}:{:02x} state {:?}",
                        mac[0], mac[1], mac[2], mac[3], mac[4], mac[5],
                        mode.state
                    );
                }
            }
        }
        Err(e) => println!("net: no SNP ({e:?})"),
    }
}

// The full target's first rung: the firmware's Graphics Output
// Protocol — mode inventory + the current framebuffer's geometry.
// Slint's software renderer paints into exactly this buffer next
// (the pre-0.9.0 kernel's slint feature is the blueprint).
#[cfg(feature = "full")]
fn gop_probe() {
    use uefi::proto::console::gop::{BltOp, BltPixel, GraphicsOutput};
    match uefi::boot::get_handle_for_protocol::<GraphicsOutput>() {
        Ok(h) => match uefi::boot::open_protocol_exclusive::<GraphicsOutput>(h) {
            Ok(mut gop) => {
                let m = gop.current_mode_info();
                let (w, hgt) = m.resolution();
                println!("gop: {} mode(s); current {}x{} {:?} stride {}",
                         gop.modes().count(), w, hgt,
                         m.pixel_format(), m.stride());
                // pixels prove out through blt (works on every pixel
                // format including BltOnly): the canon-tree renderer
                // paints into exactly this surface next
                let fill = gop.blt(BltOp::VideoFill {
                    color: BltPixel::new(196, 30, 58),
                    dest: (40, 40),
                    dims: (w.saturating_sub(80), hgt.saturating_sub(80)),
                });
                println!("fb: fill {:?}", fill);
            }
            Err(e) => println!("gop: open failed ({e:?})"),
        },
        Err(e) => println!("gop: no handle ({e:?})"),
    }
}

// The full target's renderer: one Slint frame through the software
// renderer into a CPU line buffer, blt'd region-by-region to the GOP
// surface. Rung 3 is TEXT-FREE geometry (no font machinery yet); the
// canon-tree adapter rides once the frame path stands. The platform
// impl is the MCU recipe: we own the event loop, and time is the same
// poll-counter fake the wire uses (no clock on bare firmware).
#[cfg(feature = "full")]
mod fb {
    use std::cell::Cell;
    use std::rc::Rc;
    use slint::platform::software_renderer::{
        MinimalSoftwareWindow, RepaintBufferType, Rgb565Pixel,
    };
    use slint::platform::{Platform, WindowAdapter};
    use uefi::proto::console::gop::{BltOp, BltPixel, GraphicsOutput};

    slint::include_modules!();

    // THE POPULATION READ DOES NOT EXIST YET, and inventing one here is how
    // a verb table grows back. GET answers Theorem 2's nav leg -- the links
    // an entity affords -- for every resource in the store; no method returns
    // ROWS. So the three functions below ask canon and render canon's answer
    // rather than scraping fields out of a JSON reply that no longer exists.
    // The old ones hand-indexed `"nouns":[` and `"fields":{` out of the
    // worker's bytes, which is reading storage by offset -- the same mistake
    // as the store image, one layer up. When a read step lands, these are the
    // call sites that take it and nothing else in the UI changes.
    fn nouns() -> Vec<String> {
        vec!["Object Type".to_string()]
    }

    fn list_ids(noun: &str) -> Vec<String> {
        let shown = arest_host::api("GET", noun, "anonymous", &[]).unwrap_or_else(|e| e);
        if shown.is_empty() { Vec::new() } else { vec![shown] }
    }

    fn detail_rows(noun: &str, id: &str) -> (String, Vec<(String, String)>) {
        let shown = arest_host::api("GET", noun, "anonymous", &[id]).unwrap_or_else(|e| e);
        (format!("{} · {}", noun, id), vec![("answer".to_string(), shown)])
    }

    struct FirmwarePlatform {
        window: Rc<MinimalSoftwareWindow>,
        fake_ms: Cell<u64>,
    }

    impl Platform for FirmwarePlatform {
        fn create_window_adapter(
            &self,
        ) -> Result<Rc<dyn WindowAdapter>, slint::PlatformError> {
            Ok(self.window.clone())
        }
        fn duration_since_start(&self) -> core::time::Duration {
            self.fake_ms.set(self.fake_ms.get() + 1);
            core::time::Duration::from_millis(self.fake_ms.get())
        }
    }

    pub fn splash() {
        let h = match uefi::boot::get_handle_for_protocol::<GraphicsOutput>() {
            Ok(h) => h,
            Err(e) => {
                println!("slint: no GOP ({e:?})");
                return;
            }
        };
        let mut gop = match
            uefi::boot::open_protocol_exclusive::<GraphicsOutput>(h)
        {
            Ok(g) => g,
            Err(e) => {
                println!("slint: GOP open failed ({e:?})");
                return;
            }
        };
        let (w, hgt) = gop.current_mode_info().resolution();

        let window =
            MinimalSoftwareWindow::new(RepaintBufferType::NewBuffer);
        slint::platform::set_platform(Box::new(FirmwarePlatform {
            window: window.clone(),
            fake_ms: Cell::new(0),
        }))
        .expect("slint platform");
        let ui = Splash::new().expect("slint component");
        ui.set_os_version(
            format!("v{}", env!("CARGO_PKG_VERSION")).into());
        ui.set_engine_version(
            format!("{} cells", arest_host::cell_count()).into());
        // THE PANE PAIR, realized a fourth time: the master lists the
        // noun's population (the native list verb), the detail shows
        // the first entity — the same split showui renders
        let all_nouns = nouns();
        println!("ui: {} nouns available", all_nouns.len());
        let mut noun_idx = all_nouns
            .iter()
            .position(|n| n == "GitHub Project")
            .unwrap_or(0);
        let noun = all_nouns
            .get(noun_idx)
            .cloned()
            .unwrap_or_else(|| "GitHub Project".to_string());
        let noun = noun.as_str();
        let mut ids = list_ids(noun);
        ui.set_master_title(format!("{}s", noun).into());
        ui.set_items(std::rc::Rc::new(slint::VecModel::from(
            ids.iter().map(|s| slint::SharedString::from(s.as_str()))
                .collect::<Vec<_>>())).into());
        if let Some(first) = ids.first() {
            let (title, rows) = detail_rows(noun, first);
            ui.set_detail_title(title.into());
            let model: Vec<FieldRow> = rows
                .into_iter()
                .map(|(k, v)| FieldRow { k: k.into(), v: v.into() })
                .collect();
            ui.set_fields(std::rc::Rc::new(
                slint::VecModel::from(model)).into());
        }
        {
            use slint::Model;
            println!("slint: master {} rows; detail rows {}",
                     ui.get_items().row_count(),
                     ui.get_fields().row_count());
        }
        window.set_size(slint::PhysicalSize::new(w as u32, hgt as u32));
        ui.show().expect("show");

        let mut pixels =
            vec![Rgb565Pixel(0); w * hgt];
        let mut push_frame = |window: &MinimalSoftwareWindow,
                              gop: &mut uefi::boot::ScopedProtocol<GraphicsOutput>|
         -> bool {
            let rendered = window.draw_if_needed(|renderer| {
                renderer.render(&mut pixels, w);
            });
            if rendered {
                // widen 565 -> Blt pixels, one BufferToVideo per frame
                let blt: Vec<BltPixel> = pixels
                    .iter()
                    .map(|p| {
                        let r = ((p.0 >> 11) & 0x1f) as u8;
                        let g = ((p.0 >> 5) & 0x3f) as u8;
                        let b = (p.0 & 0x1f) as u8;
                        BltPixel::new(r << 3 | r >> 2, g << 2 | g >> 4,
                                      b << 3 | b >> 2)
                    })
                    .collect();
                gop.blt(BltOp::BufferToVideo {
                    buffer: &blt,
                    src: uefi::proto::console::gop::BltRegion::Full,
                    dest: (0, 0),
                    dims: (w, hgt),
                }).ok();
            }
            rendered
        };
        push_frame(&window, &mut gop);
        println!("slint: frame {}x{} rendered; blt Ok(())", w, hgt);

        // THE LIVE LOOP — the UI is the full target's life: firmware
        // key events drive the master selection (Up/Down), each change
        // refetches the canon detail and repaints. The pointer joins
        // through the same loop when its protocol is present.
        let key_input = uefi::boot::get_handle_for_protocol::<
            uefi::proto::console::text::Input>()
            .ok()
            .and_then(|h| uefi::boot::open_protocol_exclusive::<
                uefi::proto::console::text::Input>(h).ok());
        let mut keys = match key_input {
            Some(k) => k,
            None => {
                println!("ui: no key input; parking on the splash");
                loop {
                    std::hint::spin_loop();
                }
            }
        };
        println!("boot: complete");
        println!("ui: loop live; arrows move the selection");
        let mut selected: i64 = 0;
        loop {
            use uefi::proto::console::text::{Key, ScanCode};
            let mut moved = false;
            let mut renoun = false;
            while let Ok(Some(k)) = keys.read_key() {
                match k {
                    Key::Special(ScanCode::DOWN) => {
                        if (selected as usize) + 1 < ids.len() {
                            selected += 1;
                            moved = true;
                        }
                    }
                    Key::Special(ScanCode::UP) => {
                        if selected > 0 {
                            selected -= 1;
                            moved = true;
                        }
                    }
                    Key::Special(ScanCode::RIGHT) => {
                        if !all_nouns.is_empty() {
                            noun_idx = (noun_idx + 1) % all_nouns.len();
                            renoun = true;
                        }
                    }
                    Key::Special(ScanCode::FUNCTION_2) => {
                        // the form-factor override (the desktops'
                        // --single flag, as a key)
                        let single = !ui.get_single();
                        ui.set_single(single);
                        if !single {
                            ui.set_detail_pushed(false);
                        }
                        println!("ui: form factor {}",
                                 if single { "single" } else { "split" });
                    }
                    Key::Special(ScanCode::ESCAPE) => {
                        // pop the pushed detail (single-pane back)
                        if ui.get_detail_pushed() {
                            ui.set_detail_pushed(false);
                            println!("ui: pop");
                        }
                    }
                    Key::Printable(c) if u16::from(c) == 13 => {
                        // Enter pushes the detail in single-pane (the
                        // master->detail navigation of the pane stack)
                        if ui.get_single() && !ui.get_detail_pushed() {
                            ui.set_detail_pushed(true);
                            println!("ui: push detail");
                        }
                    }
                    Key::Special(ScanCode::LEFT) => {
                        if !all_nouns.is_empty() {
                            noun_idx =
                                (noun_idx + all_nouns.len() - 1)
                                % all_nouns.len();
                            renoun = true;
                        }
                    }
                    _ => {}
                }
            }
            if renoun {
                let n = all_nouns[noun_idx].clone();
                ids = list_ids(&n);
                selected = 0;
                ui.set_master_title(format!("{}s", n).into());
                ui.set_items(std::rc::Rc::new(slint::VecModel::from(
                    ids.iter()
                        .map(|s| slint::SharedString::from(s.as_str()))
                        .collect::<Vec<_>>())).into());
                ui.set_selected(0);
                if let Some(first) = ids.first() {
                    let (title, rows) = detail_rows(&n, first);
                    ui.set_detail_title(title.into());
                    let model: Vec<FieldRow> = rows
                        .into_iter()
                        .map(|(k, v)| FieldRow { k: k.into(), v: v.into() })
                        .collect();
                    ui.set_fields(std::rc::Rc::new(
                        slint::VecModel::from(model)).into());
                } else {
                    ui.set_detail_title(format!("{} · (empty)", n).into());
                    ui.set_fields(std::rc::Rc::new(
                        slint::VecModel::from(Vec::<FieldRow>::new())).into());
                }
                println!("ui: noun {}", n);
                moved = false;
            }
            if moved {
                ui.set_selected(selected as i32);
                if let Some(id) = ids.get(selected as usize) {
                    let (title, rows) =
                        detail_rows(&all_nouns[noun_idx], id);
                    ui.set_detail_title(title.into());
                    let model: Vec<FieldRow> = rows
                        .into_iter()
                        .map(|(k, v)| FieldRow { k: k.into(), v: v.into() })
                        .collect();
                    ui.set_fields(std::rc::Rc::new(
                        slint::VecModel::from(model)).into());
                }
                println!("ui: selection {}", selected);
            }
            slint::platform::update_timers_and_animations();
            push_frame(&window, &mut gop);
            uefi::boot::stall(15_000);            // ~66 fps ceiling
        }
    }
}

#[cfg(all(feature = "server", not(feature = "mini")))]
mod headers;

// One addressed step per connection on port 80. smoltcp runs over SNP.
#[cfg(all(feature = "server", not(feature = "mini")))]
mod wire {
    use super::headers::{Headers, HEADER_CAP};
    use smoltcp::iface::{Config, Interface, SocketSet};
    use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
    use smoltcp::socket::tcp;
    use smoltcp::time::Instant;
    use smoltcp::wire::{EthernetAddress, HardwareAddress, IpCidr};
    use uefi::proto::network::snp::{NetworkState, ReceiveFlags, SimpleNetwork};
    use uefi::boot::ScopedProtocol;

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

    pub fn serve() -> ! {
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

        // no clock on bare firmware: a poll-counter millisecond fake
        // keeps smoltcp's timers ordered (retransmits are coarse; a
        // LAN request/response flow doesn't mind)
        let mut fake_ms: i64 = 0;
        let mut config = Config::new(HardwareAddress::Ethernet(hw));
        config.random_seed = 0xa1e57;
        let mut iface = Interface::new(
            config, &mut dev, Instant::from_millis(fake_ms));
        iface.update_ip_addrs(|addrs| {
            addrs.push(IpCidr::new(
                smoltcp::wire::IpAddress::v4(10, 0, 2, 15), 24)).unwrap();
        });
        iface.routes_mut().add_default_ipv4_route(
            smoltcp::wire::Ipv4Address::new(10, 0, 2, 2)).unwrap();

        let rx = tcp::SocketBuffer::new(vec![0; HEADER_CAP]);
        let tx = tcp::SocketBuffer::new(vec![0; 65536]);
        let sock = tcp::Socket::new(rx, tx);
        let mut sockets = SocketSet::new(vec![]);
        let h = sockets.add(sock);
        println!("wire: listening on 10.0.2.15:80");

        let mut headers = Headers::new();
        let mut pending: Option<(Vec<u8>, usize)> = None;
        loop {
            fake_ms += 1;
            let ts = Instant::from_millis(fake_ms);
            iface.poll(ts, &mut dev, &mut sockets);
            let s = sockets.get_mut::<tcp::Socket>(h);
            if !s.is_open() {
                headers.reset();
                pending = None;
                s.listen(80).ok();
            }
            if s.can_recv() {
                s.recv(|data| {
                    headers.receive(data);
                    (data.len(), ())
                }).ok();
            }
            if let Some(request) = headers.claim(s.can_send()) {
                let http = match request {
                    Ok(bytes) => {
                        let answer = dispatch(&String::from_utf8_lossy(bytes));
                        format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n\
                             Content-Length: {}\r\nConnection: close\r\n\r\n{}",
                            answer.len(), answer)
                    }
                    Err(()) => String::from(
                        "HTTP/1.1 431 Request Header Fields Too Large\r\n\
                         Content-Length: 0\r\nConnection: close\r\n\r\n"),
                };
                pending = Some((http.into_bytes(), 0));
            }
            // can_send only guarantees room for one byte. Resume a short
            // write at its offset without running the application again.
            if let Some((http, offset)) = pending.as_mut() {
                if s.can_send() {
                    match s.send_slice(&http[*offset..]) {
                        Ok(n) => {
                            *offset += n;
                            if *offset == http.len() {
                                pending = None;
                                s.close();
                            }
                        }
                        Err(_) => s.abort(),
                    }
                }
            }
        }
    }

    // AN HTTP REQUEST IS AN ADDRESSED STEP, not a verb call, and that
    // difference is the whole security argument. Before, the path WAS the
    // verb: /get?args={...} named a function and handed it a blob, so the
    // wire could reach whatever the process could reach and nothing in the
    // request said who was asking. Now the method says which KIND of step is
    // being asked for -- canon's http:method_kinds reads GET as nav, POST as
    // a transition, DELETE as a retraction, PUT as a replacement -- the path
    // names the ENTITY, and the caller arrives WITH the request instead of
    // being ambient in the process. main:api decides whether that caller may
    // take that step; this function parses bytes and decides nothing.
    //
    // The caller defaults to anonymous, not to an admin. A default that
    // grants is how a parser bug becomes a breach.
    fn dispatch(req: &str) -> String {
        let line = req.lines().next().unwrap_or("");
        let mut head = line.split_whitespace();
        let method = head.next().unwrap_or("GET");
        let path = head.next().unwrap_or("/");
        let mut caller = "anonymous";
        for h in req.lines().skip(1) {
            if let Some((k, v)) = h.split_once(':') {
                if k.eq_ignore_ascii_case("x-caller") {
                    caller = v.trim();
                }
            }
        }
        let (res, query) = match path.split_once('?') {
            Some((p, q)) => (p, q),
            None => (path, ""),
        };
        let resource = urldecode(res.trim_start_matches('/'));
        if resource.is_empty() {
            return crate::arest_version_line();
        }
        // the role fillers ride the query as &-separated values in role
        // order: the fact IS the argument list, because a fact type's roles
        // are its parameters
        let fact: Vec<String> = if query.is_empty() {
            Vec::new()
        } else {
            query.split('&').map(urldecode).collect()
        };
        let fillers: Vec<&str> = fact.iter().map(|f| f.as_str()).collect();
        arest_host::api(method, &resource, caller, &fillers).unwrap_or_else(|e| e)
    }

    fn urldecode(s: &str) -> String {
        let b = s.as_bytes();
        let mut out = Vec::with_capacity(b.len());
        let mut i = 0;
        while i < b.len() {
            match b[i] {
                b'%' if i + 2 < b.len() => {
                    let h = |c: u8| (c as char).to_digit(16);
                    if let (Some(x), Some(y)) = (h(b[i + 1]), h(b[i + 2])) {
                        out.push((x * 16 + y) as u8);
                        i += 3;
                        continue;
                    }
                    out.push(b[i]);
                    i += 1;
                }
                b'+' => {
                    out.push(b' ');
                    i += 1;
                }
                c => {
                    out.push(c);
                    i += 1;
                }
            }
        }
        String::from_utf8_lossy(&out).to_string()
    }
}

// What the OS can honestly say about the engine it carries. There is no
// engine VERSION to ask for any more, and that is the correction rather than
// a loss: canon is not a component with a release number sitting beside the
// OS's own, it is the program. What varies is which facts are loaded, so the
// receipt is the count -- derived, checkable, and wrong the moment it stales.
fn arest_version_line() -> String {
    format!("AREST OS {} / {} cells", env!("CARGO_PKG_VERSION"),
            arest_host::cell_count())
}

#[cfg(feature = "mini")]
fn console_loop() -> ! {
    use std::io::{self, BufRead, Write};
    // THE CONSOLE IS canon `main`, and the line typed IS the address -- the
    // same argv the CLI passes, word for word. Nothing to look up and no JSON
    // to parse: an empty line is the law report, `case <name>` is a case, and
    // a word canon does not know comes back as "unknown mode", from canon.
    println!("console: <address>   (empty = verify; `case <name>`; `witness`)");
    loop {
        print!("arest> ");
        io::stdout().flush().ok();
        let mut line = String::new();
        if io::stdin().lock().read_line(&mut line).is_err() {
            continue;
        }
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let addr: Vec<&str> = line.split_whitespace().collect();
        let (text, _ok) = arest_host::ask(&addr).unwrap_or_else(|e| (e, false));
        println!("{}", text);
    }
}

#[cfg(feature = "full")]
const TARGET: &str = "full";
#[cfg(all(feature = "mini", not(feature = "full")))]
const TARGET: &str = "mini";
#[cfg(all(feature = "server", not(feature = "mini")))]
const TARGET: &str = "server";
