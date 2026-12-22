//! One app the core built, over the evaluator: its DEFs read, the platform registered, and a verb applied.
use crate::{a, ev, load, platform, q, R, V};

/// The core's DEFs and the app's, and the registrations. base names lambda/base where it is a file.
pub fn boot(base: &str, core: &str, program: &str) -> Result<(), String> {
    load(core, "lambda/base")?;
    load(program, "app.lam")?;
    platform::register_all(base)
}

/// A verb over <database, caller, arguments>. A submit reads its offer before it writes, so the store's writer is held
/// from before that read.
pub fn invoke(db: &str, verb: &str, caller: &str, argv: V) -> R {
    let ask = || ev(&a(verb), &q(vec![a(db), a(caller), argv]));
    if verb == "verb:submit" { platform::reserve(db, ask) } else { ask() }
}
