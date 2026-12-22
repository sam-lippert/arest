use std::cell::Cell;
use std::rc::Rc;
use slint::platform::software_renderer::{
    MinimalSoftwareWindow, RepaintBufferType, Rgb565Pixel,
};
use slint::platform::{Platform, WindowAdapter};
use uefi::proto::console::gop::{BltOp, BltPixel, GraphicsOutput};

use arest_host::{a, app, at, q, show, wire::member, V};

slint::include_modules!();

// The panes read what the browser reads: a resource and its links (verb:resource). Nothing here knows a type.
fn part(db: &str, path: &[&str], name: &str) -> Vec<V> {
    let path = q(path.iter().map(|s| a(s)).collect());
    let read = app::invoke(db, "verb:resource", "", q(vec![path])).ok();
    match read.and_then(|r| member(&r, name)) { Some(V::Q(rows)) => rows.to_vec(), _ => Vec::new() }
}

// a resource's links, each by its last step
fn links(db: &str, path: &[&str]) -> Vec<String> {
    part(db, path, "links").iter()
        .filter_map(|l| match at(l, 1) { Ok(V::Q(p)) => p.last().map(show), _ => None })
        .collect()
}

fn nouns(db: &str) -> Vec<String> { links(db, &[]) }
fn list_ids(db: &str, noun: &str) -> Vec<String> { links(db, &[noun]) }

// each fact of the item, under its fact type's name
fn detail_rows(db: &str, noun: &str, id: &str) -> (String, Vec<(String, String)>) {
    let mut rows = Vec::new();
    for f in part(db, &[noun, id], "facts") {
        let (Ok(name), Ok(V::Q(facts))) = (at(&f, 0), at(&f, 1)) else { continue };
        for fact in facts.iter() {
            let V::Q(v) = fact else { continue };
            let said: Vec<String> = v.iter().map(show).filter(|v| v != id).collect();
            rows.push((show(&name), said.join(" · ")));
        }
    }
    (format!("{} · {}", noun, id), rows)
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

pub fn splash(db: &str) {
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
        format!("{} types", nouns(db).len()).into());
    // THE PANE PAIR, realized a fourth time: the master lists the
    // noun's population (the native list verb), the detail shows
    // the first entity — the same split showui renders
    let all_nouns = nouns(db);
    println!("ui: {} nouns available", all_nouns.len());
    let mut noun_idx = 0;
    let noun = all_nouns
        .get(noun_idx)
        .cloned()
        .unwrap_or_default();
    let noun = noun.as_str();
    let mut ids = list_ids(db, noun);
    ui.set_master_title(format!("{}s", noun).into());
    ui.set_items(std::rc::Rc::new(slint::VecModel::from(
        ids.iter().map(|s| slint::SharedString::from(s.as_str()))
            .collect::<Vec<_>>())).into());
    if let Some(first) = ids.first() {
        let (title, rows) = detail_rows(db, noun, first);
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
            ids = list_ids(db, &n);
            selected = 0;
            ui.set_master_title(format!("{}s", n).into());
            ui.set_items(std::rc::Rc::new(slint::VecModel::from(
                ids.iter()
                    .map(|s| slint::SharedString::from(s.as_str()))
                    .collect::<Vec<_>>())).into());
            ui.set_selected(0);
            if let Some(first) = ids.first() {
                let (title, rows) = detail_rows(db, &n, first);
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
                    detail_rows(db, &all_nouns[noun_idx], id);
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
