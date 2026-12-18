//! Guards, actions and the gnomes extensions as typed, interned IR fields.

use scxml::{ActionId, GuardId, ResolvedChart, parse_xml, resolve};

fn lower(xml: &str) -> ResolvedChart {
    resolve(&parse_xml(xml).expect("document parses")).expect("document resolves")
}

const DOC: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
  <state id="a">
    <onentry><raise event="ping"/></onentry>
    <transition event="x" target="b" cond="  ready  "><raise event="ping"/></transition>
    <transition event="y" target="b" cond="ready"><raise event="pong"/></transition>
    <transition event="z" target="b" cond="   "/>
    <transition event="w" target="b" cond="other"/>
  </state>
  <state id="b"/>
</scxml>"#;

#[test]
fn guards_are_trimmed_and_interned_once() {
    let c = lower(DOC);
    let rows = &c.transitions;
    assert_eq!(rows[0].guard_id.and_then(|g| c.guard(g)), Some("ready"));
    assert_eq!(rows[0].guard_id, Some(GuardId::new(0)));
    assert_eq!(rows[1].guard_id, Some(GuardId::new(0)));
    assert_eq!(rows[2].guard_id, None, "a blank cond is no guard");
    assert_eq!(rows[3].guard_id, Some(GuardId::new(1)));
    assert_eq!(c.guards, ["ready", "other"]);
}

#[test]
fn actions_are_referenced_by_index() {
    let c = lower(DOC);
    let a = &c.states[0];
    let rows = &c.transitions;
    // `ping` is used on entry and by the first transition: one table entry.
    assert_eq!(a.on_entry_ids, [ActionId::new(0)]);
    assert_eq!(rows[0].action_ids, [ActionId::new(0)]);
    assert_eq!(rows[1].action_ids, [ActionId::new(1)]);
    assert!(rows[2].action_ids.is_empty());
    assert_eq!(c.actions.len(), 2);
    // The accessors read the tables.
    assert_eq!(c.guard_id(" ready "), Some(GuardId::new(0)));
    assert_eq!(c.guard_id("missing"), None);
    assert_eq!(c.guard(GuardId::new(2)), None);
    assert_eq!(c.action(ActionId::new(2)), None);
    for t in &c.transitions {
        let from_table: Vec<_> = t.action_ids.iter().map(|i| &c.actions[i.index()]).collect();
        let read: Vec<_> = t.actions(&c).collect();
        assert_eq!(from_table, read);
    }
}

#[test]
fn gnomes_extensions_are_typed() {
    let path = format!(
        "{}/examples/parallel_checks.scxml",
        env!("CARGO_MANIFEST_DIR")
    );
    let c = lower(&std::fs::read_to_string(path).expect("example readable"));
    let timeout = c
        .transitions
        .iter()
        .find(|t| t.descriptors.iter().any(|d| d.name() == Some("timeout")))
        .expect("the example has a timeout row");
    assert_eq!(timeout.delay.map(|d| d.minutes()), Some(30));
    assert_eq!(
        timeout.delay.map(|d| d.to_string()).as_deref(),
        Some("PT30M")
    );

    let path = format!(
        "{}/examples/onboarding_approval.scxml",
        env!("CARGO_MANIFEST_DIR")
    );
    let c = lower(&std::fs::read_to_string(path).expect("example readable"));
    let quorums: Vec<u32> = c.transitions.iter().filter_map(|t| t.quorum).collect();
    assert!(quorums.contains(&2), "population: {quorums:?}");
}

#[test]
fn a_branch_condition_and_a_guard_share_one_entry() {
    use scxml::ActionKind;

    let c = lower(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a">
               <onentry><if cond=" ok "><raise event="yes"/></if></onentry>
               <transition event="go" target="b" cond="ok"/>
             </state>
             <state id="b"/>
           </scxml>"#,
    );
    // One text, trimmed, is one entry, whether a condition or a guard uses it.
    assert_eq!(c.guards, ["ok"]);
    assert_eq!(c.transitions[0].guard_id, c.guard_id("ok"));
    assert_eq!(c.guard_id("ok"), Some(GuardId::new(0)));
    let entry = c.states[0].on_entry_ids[0];
    let Some(ActionKind::If { cond, .. }) = c.action(entry).map(|a| &a.kind) else {
        panic!("the entry action is an if");
    };
    assert_eq!(cond, "ok");
}
