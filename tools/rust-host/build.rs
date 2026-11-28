// THE EMBEDDED LAMBDA. A target with no file system (engine/os on UEFI, feature "embedded") carries lambda in its
// image: the entry file and each part it names with `PART("p");`, read from the entry's own statements here, at build
// time, so the image holds exactly what a host reading the files would load. AREST_EMBED_ENTRY names the entry file;
// ../../arest where it is not set. Nothing is generated for any other build.
use std::path::PathBuf;

// The parts an entry text names, in order: each `PART("...")` standing outside a text.
fn part_names(src: &str) -> Vec<String> {
    let b = src.as_bytes();
    let (mut i, mut out) = (0, Vec::new());
    while i < b.len() {
        if b[i] == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i += 1;
            continue;
        }
        if b[i..].starts_with(b"PART(") {
            let mut j = i + 5;
            while j < b.len() && (b[j] as char).is_whitespace() { j += 1; }
            if j < b.len() && b[j] == b'"' {
                let s = j + 1;
                let mut e = s;
                while e < b.len() && b[e] != b'"' { e += 1; }
                out.push(String::from_utf8_lossy(&b[s..e]).into_owned());
                i = e + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=AREST_EMBED_ENTRY");
    if std::env::var_os("CARGO_FEATURE_EMBEDDED").is_none() {
        return;
    }
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let entry = std::env::var("AREST_EMBED_ENTRY").map(PathBuf::from).unwrap_or_else(|_| manifest.join("../../arest"));
    let entry = std::fs::canonicalize(&entry).unwrap_or_else(|e| panic!("embedded lambda: cannot read {}: {}", entry.display(), e));
    println!("cargo:rerun-if-changed={}", entry.display());
    let src = std::fs::read_to_string(&entry).unwrap_or_else(|e| panic!("embedded lambda: cannot read {}: {}", entry.display(), e));
    let dir = entry.parent().unwrap().to_path_buf();
    let mut out = format!("pub const LAMBDA: &str = include_str!({:?});\npub const PARTS: &[(&str, &str)] = &[\n", entry.display().to_string());
    for name in part_names(&src) {
        let p = dir.join(&name);
        println!("cargo:rerun-if-changed={}", p.display());
        out.push_str(&format!("    ({:?}, include_str!({:?})),\n", name, p.display().to_string()));
    }
    out.push_str("];\n");
    let dest = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("embedded.rs");
    std::fs::write(dest, out).unwrap();
}
