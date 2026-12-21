//! Stores a run and finishes it later: the snapshot after the first event
//! and the events left, each with the guard answers it was given, as JSON. A
//! fresh machine of the same chart restores the snapshot, takes the rest
//! with those answers, and ends where the uninterrupted run ended.
//!
//! ```bash
//! cargo run --example resume --features interpret
//! ```

use std::collections::BTreeMap;
use std::sync::Mutex;

use scxml::interpret::{Env, Event, Machine, Snapshot, guards_by_text};
use scxml::{parse_xml, resolve};
use serde::{Deserialize, Serialize};

const CHART: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="draft">
    <state id="draft"><transition event="submit" cond="complete" target="review"/></state>
    <state id="review" initial="first">
        <state id="first"><transition event="approve" target="second"/></state>
        <state id="second"><transition event="approve" cond="limits.ok" target="approved"/></state>
    </state>
    <final id="approved"/>
</scxml>
"#;

/// Where the run is, and each event left with its answers by guard text.
#[derive(Serialize, Deserialize)]
struct Stored {
    snapshot: Snapshot,
    rest: Vec<(String, BTreeMap<String, bool>)>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let ir = resolve(&parse_xml(CHART)?)?;
    let machine = Machine::try_new(&ir)?;
    let none = guards_by_text(|_| false, |_| true);
    let mut configuration = machine.initial(&Env::new(&none))?.configuration;
    let (mut snapshot, mut log) = (None, Vec::new());
    for (i, name) in ["submit", "approve", "approve"].into_iter().enumerate() {
        // Stop after the first event: keep where the run is.
        if i == 1 {
            snapshot = Some(machine.snapshot(&configuration)?);
        }
        // The host's evaluator: every guard holds; it writes each answer down.
        let asked = Mutex::new(BTreeMap::<String, bool>::new());
        let answer = |text: &str| asked.lock().map(|mut a| a.insert(text.into(), true));
        let guards = guards_by_text(|text| answer(text).is_ok(), |_| true);
        let step = machine.step(&configuration, &Event::new(name), &Env::new(&guards))?;
        configuration = step.configuration;
        log.push((name.to_string(), asked.into_inner()?));
    }
    let stored = Stored {
        snapshot: snapshot.ok_or("no snapshot")?,
        rest: log.split_off(1),
    };
    let json = serde_json::to_string(&stored)?;
    println!("stored: {json}");

    // Later, on a fresh machine of the same chart: a guard the record does
    // not hold was not asked in the run, and is answered false.
    let read: Stored = serde_json::from_str(&json)?;
    let fresh_ir = resolve(&parse_xml(CHART)?)?;
    let fresh = Machine::try_new(&fresh_ir)?;
    let mut resumed = fresh.restore(&read.snapshot)?;
    for (name, answers) in &read.rest {
        let guards = guards_by_text(|text| answers.get(text).copied().unwrap_or(false), |_| true);
        let step = fresh.step(&resumed, &Event::new(name.as_str()), &Env::new(&guards))?;
        resumed = step.configuration;
        println!("{name} -> {:?}", resumed.active);
    }
    if resumed != configuration {
        return Err("the resumed run ended elsewhere".into());
    }
    println!("as the uninterrupted run: {:?}", resumed.active);
    Ok(())
}
