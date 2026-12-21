use std::collections::BTreeSet;

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use super::datamodel::DataModel;
use super::state::{State, StateIter};

/// A complete statechart document, corresponding to the `<scxml>` root element.
///
/// This is the top-level type produced by parsing and consumed by validation,
/// export, and compilation.
///
/// A chart built in code should stay within the depth limit
/// [`crate::DEFAULT_MAX_DEPTH`] (which says how depth is counted) and
/// within the 33 levels of `<if>` and `<foreach>` actions that `parse_xml`
/// and the checks of the `sanitize` module accept. Dropping a chart never
/// recurses: the drop of a state and of an action keeps the states and
/// actions nested in it on a stack of its own. The derived `Clone`,
/// `PartialEq`, `Eq`, `Hash`, `Debug` and serde impls recurse once per level
/// of states and of actions, so a chart nested about 100,000 levels deep
/// overflows the stack in them. [`crate::diff::diff`] and
/// [`crate::stats()`] recurse neither per level of states nor per level of
/// actions. In the debug profile, on a thread with a 2 MiB stack (the default
/// of a spawned thread), all of them but `Deserialize` return for a chart
/// whose states nest four times [`Depth::CEILING`](crate::Depth::CEILING)
/// levels deep and whose deepest state holds actions nested
/// [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH) levels through `<elseif>`
/// branches. `Deserialize` is bounded by the reader that drives it instead:
/// `serde_json::from_str`, for a caller who uses it directly, refuses the
/// 128th level of JSON nesting, about 63 levels of states, and a reader
/// without such a limit recurses as deep as its input nests; `parse_json`
/// reads each state and each action through it from a text of its own, and
/// keeps no call depth per level. Action nesting is bounded by
/// [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH)
/// (32 levels below the top) in exactly these entries: the XML reader
/// (`parse_xml` and `sanitize::parse_untrusted`); the chart JSON reader
/// (`parse_json` and `sanitize::parse_json_untrusted`), while it reads;
/// `sanitize::check`; the XState readers
/// (`xstate::parse_xstate`, `xstate::parse_xstate_with_warnings`,
/// `xstate::parse_xstate_value`, `xstate::parse_xstate_value_with_warnings`
/// and `xstate::parse_xstate_untrusted`), before they read the machine;
/// `from_archived_bytes`; `validate` and `validate_all`;
/// [`crate::resolve()`] and [`crate::resolve_with`];
/// `ResolvedChart::from_json`, `from_json_with` and `from_json_unchecked`;
/// `to_xml` and `write_xml`, which refuse to write such a chart; `to_json`
/// and `to_json_string`, which refuse to write it as well; and the XState
/// writers (`to_xstate` and `xstate::to_xstate_value`), which refuse it
/// before they write anything.
/// Untrusted input is bounded by `InputLimits::max_depth` of the `sanitize`
/// module.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Statechart {
    /// Optional name for the statechart (`<scxml name="...">`).
    pub name: Option<CompactString>,

    /// The ids the chart enters first, in the order written (`<scxml initial="..">`, split on
    /// XML white space). Empty means the default entry: the first top-level state in document
    /// order. One id for most charts; several only into different regions.
    #[serde(default)]
    pub initial: Vec<CompactString>,

    /// Top-level child states.
    pub states: Vec<State>,

    /// Data model declarations.
    #[serde(default)]
    pub datamodel: DataModel,

    /// Binding type: "early" (default) or "late".
    #[serde(default)]
    pub binding: Binding,

    /// SCXML version (always "1.0" per W3C spec).
    #[serde(default = "default_version")]
    pub version: CompactString,

    /// XML namespace. Informational: `parse_xml` sets it to the SCXML
    /// namespace, `http://www.w3.org/2005/07/scxml`, and JSON and the model
    /// API may hold any text; `to_xml` and `write_xml` refuse any other text
    /// (`ScxmlError::InvalidAttribute`), as `parse_xml` reads only a
    /// document in that namespace.
    #[serde(default = "default_xmlns")]
    pub xmlns: CompactString,

    /// The text of a `<script>` directly in `<scxml>`, run when the document
    /// is loaded.
    #[serde(default)]
    pub script: Option<CompactString>,

    /// The `datamodel` attribute of `<scxml>`: the data model language the
    /// chart's expressions are written in, as written; `None` when the
    /// document names none.
    #[serde(default)]
    pub datamodel_language: Option<CompactString>,

    /// The attributes of the extension namespace on `<scxml>` that the
    /// crate does not interpret, in document order (see [`Extension`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extensions: Vec<Extension>,
}

/// An attribute of the extension namespace (`http://gnomes.dev/scxml`)
/// that the crate does not interpret, kept as written on the chart, a
/// state or a transition, the elements the model has a place for it on.
///
/// - `parse_xml` and `sanitize::parse_untrusted` keep each such attribute
///   of `<scxml>`, `<state>`, `<parallel>`, `<final>`, `<history>` and
///   `<transition>` in document order, the value as XML reads it
///   (references replaced, white space normalised); `gnomes:quorum` on a
///   `<transition>` is read as [`Transition::quorum`](crate::Transition)
///   instead. Elsewhere, where the model has no place for it (another
///   element, the `<transition>` of an `<initial>`, content kept as
///   written or a skipped element), `parse_xml` skips it with a warning and
///   `parse_untrusted` refuses it as `UnexpectedAttribute`, as it refuses
///   `gnomes:quorum` anywhere but on a `<transition>`. An element of the
///   extension namespace other than `<gnomes:action>` stays refused.
/// - `to_xml` and `write_xml` write each one back as `gnomes:name="value"`
///   with the namespace declared on `<scxml>`, and refuse a name that is not
///   an XML name without a colon (`UnsafeIdentifier` of `ExtensionName`),
///   a name that is `quorum` or that an element carries twice
///   (`UnexpectedAttribute`), and a value with a character XML 1.0 cannot
///   hold (`UnsafeText` of `ExtensionValue`).
/// - `to_json` and `to_json_string` write the list as `extensions` when it
///   is not empty, and the chart JSON readers read it back; the `sanitize`
///   checks bound a name as an identifier, at most 249 bytes so that the
///   name written after `gnomes:` stays within the 256 bytes the untrusted
///   XML reader allows a name, and a value as free text.
/// - The XState writers refuse it (`XStateGap::Extension`), since XState
///   has no place for it; DOT and Mermaid do not draw it; `diff` reports it
///   at `extensions[i]`.
/// - `validate` refuses, as the writers do, a name that is not an XML name
///   without a colon, and the name `quorum` or a name one element carries
///   twice; `resolve` does not read it, so the resolved chart and its
///   fingerprint are the same with or without it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Extension {
    /// The attribute's local name in the extension namespace: `note` for
    /// `gnomes:note`, whatever prefix the document binds.
    pub name: CompactString,
    /// The attribute's value.
    pub value: String,
}

fn default_version() -> CompactString {
    CompactString::const_new("1.0")
}

fn default_xmlns() -> CompactString {
    CompactString::const_new("http://www.w3.org/2005/07/scxml")
}

/// Data binding mode per W3C SCXML §3.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum Binding {
    /// All data items are instantiated at document load time (default per W3C §5.3).
    #[default]
    Early,
    /// Data items are instantiated when the enclosing state is first entered.
    Late,
}

impl Statechart {
    /// Create a new statechart with the given initial state and child states:
    /// its initial list holds that one id.
    pub fn new(initial: impl Into<CompactString>, states: Vec<State>) -> Self {
        Self {
            name: None,
            initial: vec![initial.into()],
            states,
            datamodel: DataModel::default(),
            binding: Binding::default(),
            version: default_version(),
            xmlns: default_xmlns(),
            script: None,
            datamodel_language: None,
            extensions: Vec::new(),
        }
    }

    /// Set the name of this statechart.
    pub fn with_name(mut self, name: impl Into<CompactString>) -> Self {
        self.name = Some(name.into());
        self
    }

    /// Set the ids the chart enters first, in order; an empty list means the
    /// default entry, the first top-level state in document order.
    pub fn with_initial<I, S>(mut self, initial: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        self.initial = initial.into_iter().map(Into::into).collect();
        self
    }

    /// Set the data model.
    pub fn with_datamodel(mut self, datamodel: DataModel) -> Self {
        self.datamodel = datamodel;
        self
    }

    /// Iterate over all states in the chart (recursive depth-first), with
    /// one stack for the whole walk.
    pub fn iter_all_states(&self) -> impl Iterator<Item = &State> {
        StateIter::new(&self.states)
    }

    /// Collect all state ids in the chart.
    pub fn all_state_ids(&self) -> Vec<&CompactString> {
        // Pre-size: most charts have < 100 states; avoid repeated doubling.
        let estimate = self.states.len() * 4; // rough heuristic for nesting
        let mut ids = Vec::with_capacity(estimate);
        ids.extend(self.iter_all_states().map(|s| &s.id));
        ids
    }

    /// Find a state by id (recursive search).
    pub fn find_state(&self, id: &str) -> Option<&State> {
        self.iter_all_states().find(|s| s.id.as_str() == id)
    }

    /// The names of every [`Extension`] on the chart, its states and its
    /// transitions, sorted, each once, to check against the names a host
    /// knows.
    ///
    /// The XML reader reads `gnomes:quorum` as
    /// [`Transition::quorum`](crate::Transition::quorum), and validation
    /// refuses an extension named `quorum`, so `quorum` is listed only for a
    /// chart built in code or read from JSON that validation would refuse.
    ///
    /// ```
    /// use scxml::{Extension, State, Statechart, Transition};
    ///
    /// let mut a = State::atomic("a");
    /// let mut go = Transition::new("go", "a");
    /// go.extensions.push(Extension { name: "step".into(), value: "submit".into() });
    /// a.transitions.push(go);
    /// let chart = Statechart::new("a", vec![a]);
    /// let register = ["step", "owner"];
    /// assert!(chart.extension_names().iter().all(|n| register.contains(n)));
    /// ```
    pub fn extension_names(&self) -> BTreeSet<&str> {
        let states = self.iter_all_states().flat_map(|s| {
            s.extensions
                .iter()
                .chain(s.transitions.iter().flat_map(|t| t.extensions.iter()))
        });
        self.extensions
            .iter()
            .chain(states)
            .map(|e| e.name.as_str())
            .collect()
    }

    /// The ids the chart enters first: its [`initial`](Self::initial) list
    /// as written, or, when the list is empty, the id of its first top-level
    /// state, which SCXML enters by default. Empty only for a chart with no
    /// state. The ids are borrowed from the chart; nothing is allocated.
    ///
    /// These are the states [`crate::resolve()`] enters first: it keeps each
    /// once, in document order, in
    /// [`ResolvedChart::initial`](crate::ResolvedChart::initial), where this
    /// list keeps a repeated id as written.
    ///
    /// ```
    /// use scxml::model::{State, Statechart};
    ///
    /// let chart = Statechart::new("b", vec![State::atomic("a"), State::atomic("b")]);
    /// assert_eq!(chart.entry_ids(), ["b"]);
    ///
    /// // No `initial`: the chart enters its first state.
    /// let chart = chart.with_initial(Vec::<&str>::new());
    /// assert!(chart.initial.is_empty());
    /// assert_eq!(chart.entry_ids(), ["a"]);
    /// ```
    pub fn entry_ids(&self) -> &[CompactString] {
        crate::resolve::chart_default_entry(self)
    }
}

impl std::fmt::Display for Statechart {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let name = self.name.as_deref().unwrap_or("unnamed");
        let mut total = 0usize;
        let mut transitions = 0usize;
        for state in self.iter_all_states() {
            total += 1;
            transitions += state.transitions.len();
        }
        write!(
            f,
            "Statechart({name}, {total} states, {transitions} transitions, initial={initial})",
            initial = self.initial.join(" "),
        )
    }
}
