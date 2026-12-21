//! Reads a protocol's annotations from a chart: attributes of the extension
//! namespace (`http://gnomes.dev/scxml`) on the chart, its states and its
//! transitions, which the crate keeps and does not interpret.
//!
//! The host checks the names against its own register in one call, then
//! reads the annotations of each row of the resolved chart through a
//! `SourceMap`, without parsing again.
//!
//! ```bash
//! cargo run --example annotations
//! ```

use scxml::resolve::SourceMap;
use scxml::{TransitionId, parse_xml, resolve};

const CHART: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml"
       version="1.0" initial="quoted" gnomes:protocol="order.v1">
    <state id="quoted" gnomes:role="seller">
        <transition event="accept" target="booked" gnomes:message="order.accept"/>
        <transition event="decline" target="closed" gnomes:message="order.decline"/>
    </state>
    <state id="booked" gnomes:role="seller">
        <transition event="settle" target="closed" gnomes:message="order.settle"
                    gnomes:deadline="T+2"/>
    </state>
    <final id="closed"/>
</scxml>
"#;

/// The names the host's register knows. An annotation outside it is
/// refused before the chart is used.
const REGISTER: [&str; 4] = ["protocol", "role", "message", "deadline"];

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let chart = parse_xml(CHART)?;
    let unknown: Vec<&str> = chart
        .extension_names()
        .into_iter()
        .filter(|name| !REGISTER.contains(name))
        .collect();
    if !unknown.is_empty() {
        return Err(format!("annotations outside the register: {unknown:?}").into());
    }

    let ir = resolve(&chart)?;
    let map = SourceMap::new(&chart);
    for i in 0..ir.transitions.len() {
        let id = TransitionId::new(u32::try_from(i)?);
        let Some(row) = map.transition(&ir, id) else {
            continue;
        };
        let role = row
            .source()
            .extensions
            .iter()
            .find(|e| e.name == "role")
            .map_or("-", |e| e.value.as_str());
        println!(
            "row {id}: transition {} of {} (role {role}): message {}, deadline {}",
            row.index(),
            row.source().id,
            row.extension("message").unwrap_or("-"),
            row.extension("deadline").unwrap_or("-"),
        );
    }
    Ok(())
}
