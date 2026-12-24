//! XState machines that are valid or nearly so: a tree of state nodes with
//! the keys a machine has, each value in one of the forms XState reads, and
//! now and then a key or a value that stands where it should not, or a text
//! cut or changed at one place.

use proptest::prelude::*;
use proptest::sample::Index;

const KEYS: &[&str] = &[
    "a", "b", "c", "d", "a.b", "é", "漢字", "e f", "1", "0", "x\\\"y", "toString", "",
];
const EVENTS: &[&str] = &[
    "go.*",
    "stop",
    "é.*",
    "*",
    "go.on.*",
    "go",
    "go.on",
    "a b",
    "",
    "error.x",
    "xstate.done.state.a",
    "done.state.a",
    "go..on",
];
const DELAYS: &[&str] = &["1000", "0", "500", "1.5", "slow", "1e3", "-1", "P1D"];
const VALUES: &[&str] = &[
    "null",
    "1",
    "-0.5e3",
    "true",
    "\"\"",
    "\"text\"",
    "[]",
    "{}",
    "[\"a\"]",
    "{\"a\":\"b\"}",
    "[null]",
    "\"\\u00e9\\ud83d\\ude00\"",
];
const ACTIONS: &[&str] = &[
    r#""act""#,
    r#"{"type":"act"}"#,
    r#"{"type":"act","params":{"p":"1","q":"é"}}"#,
    r#"{"type":"act","params":{"p":[1,{"r":null}]}}"#,
    r#"{"type":"scxml.raise","params":{"event":"stop"}}"#,
    r#"{"type":"scxml.log","params":{"label":"l","expr":"x"}}"#,
    r#"{"type":"scxml.assign","params":{"location":"v","expr":"1"}}"#,
    r#"{"type":"scxml.if","params":{"branches":[{"cond":"c","actions":["act"]},{"actions":[]}]}}"#,
    r#"{"type":"scxml.send","params":{"event":"go","delay":"1s","id":"s"}}"#,
    r#"{"type":"scxml.foreach","params":{"array":"v","item":"i","actions":["act"]}}"#,
    r#"{"type":"scxml.cancel","params":{"sendid":"s"}}"#,
    r#"{"type":"scxml.invoke","params":{"src":"x","id":"i"}}"#,
    r#"{"type":"scxml.if","params":{"branches":[]}}"#,
    r#"{"type":"scxml.nothing"}"#,
    r#"{"params":{}}"#,
    "null",
];

/// The choices a machine is made of, read one after another; past the end
/// each is the first, so a shorter tape is a smaller machine.
struct Tape {
    cells: std::vec::IntoIter<u16>,
    /// The paths of keys and the ids of the nodes made so far.
    paths: Vec<String>,
    ids: Vec<String>,
    /// How many forms that a machine cannot hold are drawn, of a hundred.
    odd: usize,
}

impl Tape {
    fn below(&mut self, n: usize) -> usize {
        usize::from(self.cells.next().unwrap_or(0)) % n
    }

    /// True `of` times in a hundred, never past the end.
    fn chance(&mut self, of: usize) -> bool {
        self.below(100) >= 100 - of
    }

    /// One of the first `sound` of `list`, or, as often as this machine has
    /// odd forms, any.
    fn one(&mut self, list: &[&'static str], sound: usize) -> &'static str {
        let odd = self.odd;
        let n = if self.chance(odd) { list.len() } else { sound };
        list[self.below(n)]
    }

    fn actions(&mut self) -> String {
        if self.chance(30) {
            return self.one(ACTIONS, 11).to_string();
        }
        let n = self.below(3);
        let list: Vec<&str> = (0..n).map(|_| self.one(ACTIONS, 11)).collect();
        format!("[{}]", list.join(","))
    }

    /// A target: a path, an id, or a name below the source.
    fn target(&mut self) -> String {
        let form = self.below(8);
        let path = |tape: &mut Self| {
            let at = tape.below(tape.paths.len().max(1));
            tape.paths.get(at).cloned().unwrap_or_default()
        };
        let text = match form {
            0..=3 => format!("#m.{}", path(self)),
            4 => path(self)
                .rsplit('.')
                .next()
                .unwrap_or_default()
                .to_string(),
            5 => format!(".{}", path(self).rsplit('.').next().unwrap_or_default()),
            6 if !self.ids.is_empty() => {
                let at = self.below(self.ids.len());
                format!("#{}", self.ids[at])
            }
            _ => path(self),
        };
        format!("\"{text}\"")
    }

    fn targets(&mut self) -> String {
        if self.chance(15) {
            format!("[{},{}]", self.target(), self.target())
        } else {
            self.target()
        }
    }

    fn row(&mut self) -> String {
        if self.chance(35) {
            return self.targets();
        }
        let mut row = Entries::default();
        if !self.chance(25) {
            row.put("target", self.targets());
        }
        if self.chance(40) {
            let guard = [
                r#""g""#,
                r#""h""#,
                r#"{"type":"g"}"#,
                r#"{"type":"k","params":{"n":1}}"#,
            ];
            row.put("guard", guard[self.below(4)].into());
        }
        if self.chance(40) {
            row.put("actions", self.actions());
        }
        if self.chance(50) {
            row.put("reenter", ["true", "false"][self.below(2)].into());
        }
        self.odd_key(&mut row);
        row.text()
    }

    fn rows(&mut self) -> String {
        if self.chance(25) {
            format!("[{},{}]", self.row(), self.row())
        } else {
            self.row()
        }
    }

    /// Now and then a key XState does not read here.
    fn odd_key(&mut self, into: &mut Entries) {
        let odd = self.odd;
        if self.chance(odd) {
            let key = [
                "description",
                "meta",
                "tags",
                "target",
                "states",
                "initial",
                "history",
                "type",
                "on",
                "id",
                "actions",
                "output",
                "__proto__",
                "a/b~c",
            ];
            let at = self.below(key.len());
            into.put(key[at], VALUES[self.below(VALUES.len())].into());
        }
    }

    /// The key of a child, not one of `taken`.
    fn key(&mut self, path: &str, taken: &[String]) -> String {
        let drawn = self.one(KEYS, 4);
        if !taken.iter().any(|key| key == drawn) && self.chance(30) {
            return drawn.to_string();
        }
        format!("s{}{}", path.matches('.').count(), self.paths.len())
    }

    /// The children of the node at `path`, named and entered in `paths`, in
    /// full: each row may then name any state of the machine.
    fn plan(&mut self, path: &str, depth: usize, root: bool) -> Vec<Plan> {
        let mut taken: Vec<String> = Vec::new();
        let n = if depth == 0 { 0 } else { 1 + self.below(3) };
        for _ in 0..n {
            let key = self.key(path, &taken);
            if !taken.contains(&key) {
                taken.push(key);
            }
        }
        let mut plans = Vec::new();
        for key in taken {
            let at = if path.is_empty() {
                key.clone()
            } else {
                format!("{path}.{key}")
            };
            self.paths.push(at.clone());
            let id = self.chance(15).then(|| format!("id{}", self.ids.len()));
            self.ids.extend(id.clone());
            let kind = self.below(if root { 9 } else { 10 });
            let children = match kind {
                4..=7 => self.plan(&at, depth - 1, false),
                _ => Vec::new(),
            };
            plans.push(Plan {
                key,
                id,
                kind,
                children,
            });
        }
        plans
    }

    /// The keys of a node of `kind` and of `children`.
    fn node(&mut self, plan: &Plan) -> Entries {
        let mut node = Entries::default();
        if let Some(id) = &plan.id {
            node.put("id", format!("\"{id}\""));
        }
        let first = plan.children.first().map(|child| child.key.clone());
        match (plan.kind, &first) {
            (4..=6, Some(first)) => {
                let initial = if self.chance(15) {
                    format!(r#"{{"target":"{first}","actions":{}}}"#, self.actions())
                } else {
                    format!("\"{first}\"")
                };
                node.put("initial", initial);
            }
            (7, Some(_)) => node.put("type", "\"parallel\"".into()),
            (8, _) => node.put("type", "\"final\"".into()),
            (9, _) => {
                node.put("type", "\"history\"".into());
                if self.chance(50) {
                    let kind = ["\"deep\"", "\"shallow\"", "true"];
                    node.put("history", kind[self.below(3)].into());
                }
                if self.chance(50) {
                    node.put("target", self.targets());
                }
                self.odd_key(&mut node);
                return node;
            }
            _ => {}
        }
        for key in ["entry", "exit"] {
            if self.chance(25) {
                node.put(key, self.actions());
            }
        }
        if plan.kind != 8 {
            self.behaviour(&mut node);
        }
        if !plan.children.is_empty() {
            let mut states = Entries::default();
            for child in &plan.children {
                let text = self.node(child).text();
                states.put(&child.key, text);
            }
            node.put("states", states.text());
        }
        self.odd_key(&mut node);
        node
    }

    fn behaviour(&mut self, node: &mut Entries) {
        if self.chance(60) {
            let mut on = Entries::default();
            for _ in 0..1 + self.below(2) {
                let sound = if self.chance(15) { 7 } else { 5 };
                let event = self.one(EVENTS, sound);
                on.put(event, self.rows());
            }
            node.put("on", on.text());
        }
        if self.chance(10) {
            node.put("always", self.rows());
        }
        if self.chance(15) {
            let mut after = Entries::default();
            for _ in 0..1 + self.below(2) {
                let delay = self.one(DELAYS, 3);
                after.put(delay, self.rows());
            }
            node.put("after", after.text());
        }
        if self.chance(8) {
            node.put("onDone", self.rows());
        }
    }
}

struct Plan {
    key: String,
    id: Option<String>,
    kind: usize,
    children: Vec<Plan>,
}

/// The entries of an object, each key once, as JSON.
#[derive(Default)]
struct Entries(Vec<(String, String)>);

impl Entries {
    fn put(&mut self, key: &str, value: String) {
        if !self.0.iter().any(|(k, _)| k == key) {
            self.0.push((key.to_string(), value));
        }
    }

    fn text(&self) -> String {
        let entries: Vec<String> = self
            .0
            .iter()
            .map(|(key, value)| format!("\"{key}\":{value}"))
            .collect();
        format!("{{{}}}", entries.join(","))
    }
}

fn machine(cells: Vec<u16>, odd: usize) -> String {
    let mut tape = Tape {
        cells: cells.into_iter(),
        paths: Vec::new(),
        ids: Vec::new(),
        odd,
    };
    let own = tape.chance(20);
    let mut children = tape.plan("", 3, true);
    if children.is_empty() {
        children.extend(tape.plan("", 1, true));
    }
    let mut node = Entries::default();
    node.put("id", "\"m\"".into());
    if own && tape.chance(40) {
        node.put("type", "\"parallel\"".into());
    } else if let Some(first) = children.first() {
        node.put("initial", format!("\"{}\"", first.key));
    }
    if own {
        tape.behaviour(&mut node);
    }
    if tape.chance(20) {
        node.put("context", r#"{"v":[1,2.50],"w":{"x":"é"},"u":null}"#.into());
    }
    let mut states = Entries::default();
    for child in &children {
        let text = tape.node(child).text();
        states.put(&child.key, text);
    }
    node.put("states", states.text());
    tape.odd_key(&mut node);
    node.text()
}

/// A machine whose forms are nearly all sound.
pub fn arb_machine() -> impl Strategy<Value = String> {
    let odd = prop_oneof![3 => Just(0), 1 => Just(4)];
    (prop::collection::vec(any::<u16>(), 0..400), odd).prop_map(|(cells, odd)| machine(cells, odd))
}

/// A machine with odd forms, or with its text changed at one place: cut off,
/// a piece lost, doubled or put in.
pub fn arb_near_machine() -> impl Strategy<Value = String> {
    let edit = prop::option::of((0..4u8, any::<Index>(), any::<Index>(), 0..VALUES.len()));
    let cells = prop::collection::vec(any::<u16>(), 0..400);
    (cells, 0..25usize, edit).prop_map(|(cells, odd, edit)| {
        let text = machine(cells, odd);
        let Some((kind, from, to, value)) = edit else {
            return text;
        };
        let border = |index: Index| {
            let mut at = index.index(text.len() + 1);
            while !text.is_char_boundary(at) {
                at -= 1;
            }
            at
        };
        let (from, to) = (border(from), border(to));
        let (from, to) = (from.min(to), from.max(to));
        match kind {
            0 => text[..from].to_string(),
            1 => format!("{}{}", &text[..from], &text[to..]),
            2 => format!("{}{}", &text[..to], &text[from..]),
            _ => format!("{}{}{}", &text[..from], VALUES[value], &text[from..]),
        }
    })
}
