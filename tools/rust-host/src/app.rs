//! One app the core built, over the evaluator: its DEFs read, the platform registered, and a verb applied.
use crate::{a, ev, load, platform, q, R, V};

/// The DEFs of the core, of the store's driver and of the app, and the registrations. base names lambda/base where it is a
/// file.
pub fn boot(base: &str, core: &str, driver: &str, program: &str) -> Result<(), String> {
    load(core, "lambda/base")?;
    load(driver, "the store's driver")?;
    load(program, "app.lam")?;
    platform::register_all(base)
}

/// A verb over <database, caller, arguments>. What reads the store to say what it writes holds the store's writer from
/// before it reads (lambda/base's host:holds).
pub fn invoke(db: &str, verb: &str, caller: &str, argv: V) -> R {
    let ask = || ev(&a(verb), &q(vec![a(db), a(caller), argv]));
    if crate::show(&ev(&a("host:holds"), &a(verb))?) == "T" { platform::reserve(db, ask) } else { ask() }
}
