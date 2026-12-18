//! Golden fingerprints: a drift in the IR or in its canonical serialisation is a
//! failed test with a visible diff.
//!
//! The golden is `tests/golden/fingerprints.v<FINGERPRINT_VERSION>.txt`, one
//! line per example. It is frozen, and a bless refuses to change it; the rule
//! is in `tests/common/golden.rs`. After an intended change, put the marker
//! line back as its first line, regenerate it with
//! `SCXML_BLESS=1 cargo test --test ir_fingerprint`, review its diff like any
//! other change, and remove the marker again before a release, which refuses
//! an unfrozen golden. A fingerprint change is a contract change, and goes
//! into the changelog.

#[path = "common/examples.rs"]
pub mod examples;
#[path = "common/golden.rs"]
pub mod golden;

use std::path::{Path, PathBuf};

use golden::{MARKER, Marker, compare};
use scxml::{FINGERPRINT_VERSION, parse_xml, resolve};

/// The golden file of the fingerprints of this version.
fn golden_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/golden")
        .join(format!("fingerprints.v{FINGERPRINT_VERSION}.txt"))
}

/// What the golden holds: a header naming the version, then each example
/// and its fingerprint, one line each, in name order.
fn current() -> String {
    let mut out = format!("# canonical form version {FINGERPRINT_VERSION}, SHA-256\n");
    for (name, chart) in examples::all_resolved() {
        out.push_str(&format!("{name} {}\n", chart.fingerprint()));
    }
    out
}

fn bless() -> bool {
    std::env::var_os("SCXML_BLESS").is_some()
}

#[test]
fn example_fingerprints_match_the_golden_file() {
    if let Err(e) = compare(&golden_path(), &current(), Marker::FirstLine, bless()) {
        panic!("{e}");
    }
}

#[test]
fn every_example_has_one_golden_line_and_no_line_is_orphaned() {
    let path = golden_path();
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("{} cannot be read: {e}", path.display()));
    let mut named: Vec<&str> = text
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| line.split(' ').next().unwrap_or(line))
        .collect();
    let lines = named.len();
    named.sort_unstable();
    named.dedup();
    assert_eq!(lines, named.len(), "an example has two lines");
    assert_eq!(named, examples::names(), "the golden's examples");
}

/// A folder of its own for a test that writes files, under the temporary
/// folder, named by the test and the process.
struct Scratch(PathBuf);

impl Scratch {
    fn new(test: &str) -> Self {
        let path = std::env::temp_dir().join(format!("scxml-{test}-{}", std::process::id()));
        std::fs::create_dir_all(&path).expect("the scratch folder is created");
        Self(path)
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// Remove the files of `names`, then the folder, each by its name.
    fn remove(self, names: &[&str]) {
        for name in names {
            let path = self.file(name);
            if path.exists() {
                std::fs::remove_file(&path).expect("a scratch file is removed");
            }
        }
        std::fs::remove_dir(&self.0).expect("the scratch folder is removed");
    }
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).expect("the golden is read")
}

#[test]
fn a_bless_overwrites_an_unfrozen_golden_and_refuses_a_frozen_one() {
    let scratch = Scratch::new("bless-rule");
    let text = scratch.file("golden.txt");
    let json = scratch.file("golden.json");
    let json_mark = scratch.file("golden.json.unfrozen");

    // A missing golden: refused without a bless, created unfrozen with one.
    assert!(compare(&text, "one\n", Marker::FirstLine, false).is_err());
    assert!(!text.exists(), "a refusal writes nothing");
    assert_eq!(compare(&text, "one\n", Marker::FirstLine, true), Ok(()));
    assert_eq!(read(&text), format!("{MARKER}\none\n"));
    assert_eq!(compare(&json, "{}", Marker::Beside, true), Ok(()));
    assert_eq!(
        read(&json),
        "{}",
        "the marker of a JSON golden is not in it"
    );
    assert!(json_mark.exists(), "the marker beside a JSON golden");

    // An unfrozen golden: equal content passes either way, the marker
    // stripped; other content fails without a bless and is overwritten with
    // one, the marker kept.
    assert_eq!(compare(&text, "one\n", Marker::FirstLine, false), Ok(()));
    assert_eq!(compare(&text, "one\n", Marker::FirstLine, true), Ok(()));
    assert!(compare(&text, "two\n", Marker::FirstLine, false).is_err());
    assert_eq!(read(&text), format!("{MARKER}\none\n"));
    assert_eq!(compare(&text, "two\n", Marker::FirstLine, true), Ok(()));
    assert_eq!(read(&text), format!("{MARKER}\ntwo\n"));
    assert!(compare(&json, "[]", Marker::Beside, false).is_err());
    assert_eq!(compare(&json, "[]", Marker::Beside, true), Ok(()));
    assert_eq!(read(&json), "[]");

    // A frozen golden: its marker gone, equal content still passes, and a
    // bless of other content is refused and leaves the file byte-equal.
    std::fs::write(&text, "two\n").expect("the marker is removed");
    std::fs::remove_file(&json_mark).expect("the marker file is removed");
    assert_eq!(compare(&text, "two\n", Marker::FirstLine, false), Ok(()));
    assert_eq!(compare(&json, "[]", Marker::Beside, true), Ok(()));
    let before = std::fs::read(&text).expect("the golden is read");
    assert!(compare(&text, "three\n", Marker::FirstLine, true).is_err());
    assert_eq!(std::fs::read(&text).expect("the golden is read"), before);
    let before = std::fs::read(&json).expect("the golden is read");
    assert!(compare(&json, "{}", Marker::Beside, true).is_err());
    assert_eq!(std::fs::read(&json).expect("the golden is read"), before);
    assert!(!json_mark.exists(), "a refused bless writes no marker");
    // A text golden whose first line is not the marker is frozen.
    assert!(compare(&text, "three\n", Marker::FirstLine, false).is_err());

    scratch.remove(&["golden.txt", "golden.json", "golden.json.unfrozen"]);
}

#[test]
fn reformatted_source_has_the_same_fingerprint() {
    let a = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
        <state id="s"><transition event="go" target="t" cond=" ok "/></state><final id="t"/></scxml>"#;
    let b = r#"<scxml initial="s" version="1.0" xmlns="http://www.w3.org/2005/07/scxml">
        <state id="s">
          <transition cond="ok" target="t" event="go"/>
        </state>
        <final id="t"/>
      </scxml>"#;
    let fa = resolve(&parse_xml(a).expect("parses"))
        .expect("resolves")
        .fingerprint();
    let fb = resolve(&parse_xml(b).expect("parses"))
        .expect("resolves")
        .fingerprint();
    assert_eq!(fa, fb);
}

#[test]
fn a_semantic_change_moves_the_fingerprint() {
    let base = |target: &str| {
        let xml = format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
                 <state id="s"><transition event="go" target="{target}"/></state>
                 <final id="t"/><final id="u"/></scxml>"#
        );
        resolve(&parse_xml(&xml).expect("parses"))
            .expect("resolves")
            .fingerprint()
    };
    assert_ne!(base("t"), base("u"));
}

/// `p`, a compound state entered at `a`, holding `a` and the final `b`, with
/// the initial actions `initial_actions`.
fn with_initial_actions(initial_actions: Vec<scxml::Action>) -> scxml::Statechart {
    use scxml::{State, Statechart, Transition};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    let mut p = State::compound("p", "a", vec![a, State::final_state("b")]);
    p.initial_actions = initial_actions;
    Statechart::new("p", vec![p])
}

#[test]
fn initial_content_moves_the_fingerprint() {
    use scxml::Action;

    let fingerprint = |chart: &scxml::Statechart| resolve(chart).expect("resolves").fingerprint();
    let none = fingerprint(&with_initial_actions(Vec::new()));
    let raise = fingerprint(&with_initial_actions(vec![Action::raise("start")]));
    let other = fingerprint(&with_initial_actions(vec![Action::raise("begin")]));
    assert_ne!(none, raise);
    assert_ne!(raise, other);
}

/// `a -> b`, with `chart_items` in the chart's data model and `state_items`
/// in `a`'s.
fn with_data(
    chart_items: Vec<scxml::DataItem>,
    state_items: Vec<scxml::DataItem>,
) -> scxml::Statechart {
    use scxml::{DataModel, State, Statechart, Transition};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    a.datamodel = DataModel { items: state_items };
    Statechart::new("a", vec![a, State::final_state("b")])
        .with_datamodel(DataModel { items: chart_items })
}

fn item(id: &str, expr: &str) -> scxml::DataItem {
    scxml::DataItem {
        id: id.into(),
        value: Some(scxml::DataValue::Expr(expr.into())),
    }
}

#[test]
fn state_data_moves_the_fingerprint() {
    let fingerprint = |chart: &scxml::Statechart| resolve(chart).expect("resolves").fingerprint();
    // Two charts that differ only in a data item of a state.
    let one = fingerprint(&with_data(Vec::new(), vec![item("x", "1")]));
    let two = fingerprint(&with_data(Vec::new(), vec![item("x", "2")]));
    assert_ne!(one, two);
    assert_ne!(one, fingerprint(&with_data(Vec::new(), Vec::new())));
    // Two charts that differ only in where one item stands.
    let in_chart = fingerprint(&with_data(vec![item("x", "1")], Vec::new()));
    assert_ne!(in_chart, one);
}

#[test]
fn binding_moves_the_fingerprint() {
    use scxml::Binding;

    let bound = |binding: Binding| {
        let mut chart = with_data(vec![item("x", "1")], Vec::new());
        chart.binding = binding;
        resolve(&chart).expect("resolves")
    };
    let late = bound(Binding::Late);
    assert_ne!(bound(Binding::Early).fingerprint(), late.fingerprint());
    #[cfg(feature = "json")]
    assert_eq!(late.to_json().expect("exports")["chart"]["binding"], "late");
}

/// The golden dump of the canonical bytes of the chart of every form.
fn dump_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/golden/canonical_bytes.hex")
}

/// What the dump holds: a line naming the version, then the canonical bytes
/// of the chart of every form, 32 bytes a line in lowercase hex.
fn dump() -> String {
    let ir = resolve(&examples::every_form()).expect("the chart of every form resolves");
    let mut out =
        format!("# canonical bytes of the chart of every form, version {FINGERPRINT_VERSION}\n");
    for line in ir.canonical_bytes().chunks(32) {
        for byte in line {
            out.push_str(&format!("{byte:02x}"));
        }
        out.push('\n');
    }
    out
}

#[test]
fn canonical_bytes_match_the_golden_dump() {
    if let Err(e) = compare(&dump_path(), &dump(), Marker::FirstLine, bless()) {
        panic!("{e}");
    }
}
