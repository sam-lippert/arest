#![feature(uefi_std)]  // std::os::uefi::env — nightly, same as the target itself

//! One app served by the core on bare UEFI firmware, a peer of tools/rust-host's arest-serve. The firmware boots this
//! image, and the volume it booted from holds the store directory, \arest: the core (base), the app's DEFs (app.lam)
//! and the database (store.db). Rust's std for this target reads the volume and prints on the firmware's console;
//! src/sqlite.rs gives SQLite a file system over the same volume, so a commit is on the disk when it is answered.
//!
//! server  the generated HTTP on port 80 (tools/rust-host/src/http.rs), headless
//! mini    a console: <verb> [JSON arguments]
//! full    the panes on the framebuffer, through Slint

mod sqlite;
#[cfg(all(feature = "server", not(feature = "mini")))]
mod wire;
#[cfg(feature = "full")]
mod fb;

const BASE: &str = r"\arest\base";
const DRIVER: &str = r"\arest\sqlite";
const PROGRAM: &str = r"\arest\app.lam";
const STORE: &str = r"\arest\store.db";

// The core recurses as deep as the values it is given, far past the 128 KB of stack firmware gives an image, and
// there is no thread to give more to: the work runs on a stack of its own.
const STACK: usize = 512 << 20;

fn deep(work: extern "efiapi" fn()) {
    let stack = Vec::<u8>::with_capacity(STACK);
    let top = (stack.as_ptr() as usize + STACK) & !15;
    unsafe {
        std::arch::asm!(
            "mov r12, rsp",
            "mov rsp, {top}",
            "sub rsp, 32",
            "call {work}",
            "mov rsp, r12",
            top = in(reg) top, work = in(reg) work, out("r12") _, clobber_abi("efiapi"),
        );
    }
    drop(stack);
}

fn boot() -> Result<(), String> {
    sqlite::configure()?;
    if !std::fs::exists(STORE).map_err(|e| e.to_string())? {
        return Err(format!("there is no {}; the Java host's Compile writes one", STORE));
    }
    let read = |p: &str| std::fs::read_to_string(p).map_err(|e| format!("cannot read {}: {}", p, e));
    arest_host::app::boot(BASE, &read(BASE)?, &read(DRIVER)?, &read(PROGRAM)?)
}

fn main() {
    println!("AREST OS {}", env!("CARGO_PKG_VERSION"));
    println!("target: {}", TARGET);
    deep(run);
    // the harness kills QEMU at its cap; there is nothing to return to on a machine of its own
    loop {
        std::hint::spin_loop();
    }
}

extern "efiapi" fn run() {
    if let Err(e) = boot() {
        println!("boot refused: {}", e);
        return;
    }
    println!("store: {} definitions", arest_host::def_count());
    net_probe();
    #[cfg(feature = "full")]
    gop_probe();
    #[cfg(feature = "full")]
    fb::splash(STORE);
    println!("boot: complete");
    #[cfg(all(feature = "server", not(feature = "mini")))]
    wire::serve(STORE);
    #[cfg(all(feature = "mini", not(feature = "full")))]
    console_loop();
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

// One line in, <verb> [JSON arguments], and the verb's answer out as JSON. The firmware shows no key that is typed, and
// its Enter is a carriage return.
#[cfg(all(feature = "mini", not(feature = "full")))]
fn typed() -> String {
    use std::io::{self, Read, Write};
    let mut line = Vec::new();
    for b in io::stdin().lock().bytes().map_while(Result::ok) {
        match b {
            b'\r' | b'\n' => break,
            8 | 127 => {
                while line.pop().is_some_and(|b| b & 0xC0 == 0x80) {}
                print!("\u{8} \u{8}");
            }
            _ => {
                line.push(b);
                if let Some(c) = line.utf8_chunks().last().filter(|c| c.invalid().is_empty()) {
                    print!("{}", c.valid().chars().next_back().unwrap_or(' '));
                }
            }
        }
        io::stdout().flush().ok();
    }
    println!();
    String::from_utf8_lossy(&line).into_owned()
}

#[cfg(all(feature = "mini", not(feature = "full")))]
fn console_loop() -> ! {
    use arest_host::{a, app, q, wire, V};
    use std::io::Write;
    println!("console: <verb> [JSON arguments]");
    loop {
        print!("arest> ");
        std::io::stdout().flush().ok();
        let line = typed();
        let (verb, given) = line.trim().split_once(' ').unwrap_or((line.trim(), "[]"));
        if verb.is_empty() {
            continue;
        }
        let said = wire::parse(given).and_then(|v| {
            let args = if matches!(v, V::Q(_)) { v } else { q(vec![a(&arest_host::show(&v))]) };
            app::invoke(STORE, &format!("verb:{}", verb), "", args)
        });
        let mut out = String::new();
        match said { Ok(v) => wire::write(&v, &mut out), Err(e) => out = e }
        println!("{}", out);
    }
}

#[cfg(feature = "full")]
const TARGET: &str = "full";
#[cfg(all(feature = "mini", not(feature = "full")))]
const TARGET: &str = "mini";
#[cfg(all(feature = "server", not(feature = "mini")))]
const TARGET: &str = "server";
