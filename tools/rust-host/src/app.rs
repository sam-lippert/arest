//! One app the core built, over the evaluator: its DEFs read, the platform registered, and a verb applied.
use crate::{a, ev, load, platform, q, R, V};

/// The core's DEFs and the app's, and the registrations. base names lambda/base where it is a file.
pub fn boot(base: &str, core: &str, program: &str) -> Result<(), String> {
    load(core, "lambda/base")?;
    load(program, "app.lam")?;
    platform::register_all(base)
}

/// A verb over <database, caller, arguments>. What reads the store to say what it writes holds the store's writer from
/// before it reads: submit its offer, create the next number, replay the triggers that wait.
pub fn invoke(db: &str, verb: &str, caller: &str, argv: V) -> R {
    let ask = || ev(&a(verb), &q(vec![a(db), a(caller), argv]));
    if matches!(verb, "verb:submit" | "verb:create" | "verb:replay") { platform::reserve(db, ask) } else { ask() }
}
