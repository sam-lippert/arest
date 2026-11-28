// The lambda laws over the booted base on the Rust host, one by one, a peer of tools/js-runner/laws.js and
// tools/cs-runner/laws: boot the store once (main:boot over the cells), apply each named law to it, and
// print its name, its answer and its time.
//
//   arest-laws <list-file | law...>

fn run() -> i32 {
    let mut names: Vec<String> = std::env::args().skip(1).collect();
    if names.len() == 1 && std::path::Path::new(&names[0]).is_file() {
        names = std::fs::read_to_string(&names[0]).unwrap_or_default().lines()
            .map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect();
    }
    if let Err(e) = arest_host::load_from_env().and_then(|l| arest_host::platform::register_all(&l)) {
        eprintln!("{}", e);
        return 2;
    }
    // AREST_DUMP=<file>: every cell loaded, one "<name>\t<body>" a line in load order, in the one spelling
    // every host's law run writes, so two loads compare line for line. Nothing is booted.
    if let Ok(p) = std::env::var("AREST_DUMP_TEXT") {
        let t = arest_host::ev(&arest_host::a("module:text"), &arest_host::q(vec![])).map(|v| arest_host::show(&v)).unwrap_or_else(|e| e);
        std::fs::write(&p, t).expect("dump text");
        if std::env::var("AREST_DUMP").is_err() { return 0; }
    }
    if let Ok(p) = std::env::var("AREST_DUMP") {
        let mut out = String::new();
        if let arest_host::V::Q(cells) = arest_host::cells() {
            for c in cells.iter() {
                if let arest_host::V::Q(c) = c {
                    out.push_str(&arest_host::show(&c[1]));
                    out.push('\t');
                    arest_host::write_value(&c[2], &mut out);
                    out.push('\n');
                }
            }
        }
        std::fs::write(&p, out).expect("dump");
        return 0;
    }
    let t = std::time::Instant::now();
    let store = match arest_host::boot_store() {
        Ok(s) => s,
        Err(e) => { println!("boot ERROR {}", e); return 2; }
    };
    println!("boot {} ms{}", t.elapsed().as_millis(), if std::env::var("AREST_PROFILE").is_ok() { format!(", {} named applications", arest_host::applications()) } else { String::new() });
    for (n, c) in arest_host::profile(if std::env::var("AREST_PROFILE_ALL").is_ok() { usize::MAX } else { 60 }) { println!("  profile boot {} {}", c, n); }
    for l in arest_host::profile_callers(12) { println!("  callers {}", l); }
    for l in arest_host::profile_recomputed(25) { println!("  recomputed boot {}", l); }
    // AREST_CASES=<golden tsv> AREST_CASES_OUT=<file>: each case of the table answered over the store booted once, as
    // main answers the address <case, name> (main:on over the booted store), one "<name>\tA(...)" a line; a bottom
    // or an empty text is <refused>, as the case tests record it.
    if let Ok(golden) = std::env::var("AREST_CASES") {
        let t = std::time::Instant::now();
        let (mut out, mut refused, mut n) = (String::new(), 0, 0);
        for line in std::fs::read_to_string(&golden).unwrap_or_default().lines() {
            let name = match line.split_once('\t') { Some((k, _)) => k, None => continue };
            n += 1;
            let addr = arest_host::q(vec![store.clone(), arest_host::q(vec![arest_host::a("case"), arest_host::a(name)])]);
            let mut s = match arest_host::ev(&arest_host::a("main:on"), &addr) {
                Ok(arest_host::V::Q(v)) if !v.is_empty() => arest_host::show(&v[0]).trim().to_string(),
                _ => String::new(),
            };
            if s.is_empty() { s = "<refused>".to_string(); refused += 1; }
            out.push_str(name);
            out.push('\t');
            arest_host::write_value(&arest_host::a(&s), &mut out);
            out.push('\n');
        }
        std::fs::write(std::env::var("AREST_CASES_OUT").unwrap_or_else(|_| "cases.out".to_string()), out).expect("cases");
        println!("{} cases, {} refused, {} ms", n, refused, t.elapsed().as_millis());
        return 0;
    }
    let profiling = std::env::var("AREST_PROFILE").is_ok();
    if profiling { arest_host::profile_reset(); }
    let mut bad = 0;
    for l in &names {
        let t = std::time::Instant::now();
        let r = match arest_host::ev(&arest_host::a(l), &store) {
            Ok(arest_host::V::Q(v)) => {
                let shown = if std::env::var("LAWSHOW").is_ok() { format!(" {}", arest_host::show(&arest_host::V::Q(v.clone())).chars().take(6000).collect::<String>()) } else { String::new() };
                format!("SEQ {}{}", v.len(), shown)
            }
            Ok(v) => arest_host::show(&v),
            Err(e) => { let s = format!("ERROR {}", e.replace('\n', " ")); s.chars().take(260).collect() }
        };
        if r != "T" { bad += 1; }
        println!("{} {} {} ms", l, r, t.elapsed().as_millis());
        if profiling {
            println!("  applications {} {}", l, arest_host::applications());
            for (n, c) in arest_host::profile(40) { println!("  profile {} {} {}", l, c, n); }
            for x in arest_host::profile_callers(10) { println!("  callers {} {}", l, x); }
            for x in arest_host::profile_recomputed(25) { println!("  recomputed {} {}", l, x); }
            arest_host::profile_reset();
        }
    }
    println!("{} laws, {} not T", names.len(), bad);
    if bad == 0 { 0 } else { 1 }
}

fn main() {
    std::process::exit(arest_host::deep(run));
}
