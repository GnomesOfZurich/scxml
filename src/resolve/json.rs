//! The JSON form of the resolved IR (feature `json`): the envelope of
//! layout 1, its writer and its readers.
//!
//! The envelope is `{ "format": "scxml-ir", "layout": 1,
//! "fingerprint_version": 2, "fingerprint": "<64 hex digits>", "chart": {..} }`.
//! [`RESOLVED_CHART_SCHEMA`] describes it, closed at every level.

use std::collections::HashMap;
use std::fmt;
use std::marker::PhantomData;

use serde::de::{self, DeserializeSeed, IgnoredAny, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Serialize};

use super::{FINGERPRINT_VERSION, Fingerprint, IR_LAYOUT, IrError, ResolveLimits, ResolvedChart};
use crate::error::{Limit, Result, ScxmlError, serde_message};
use crate::model::action::{MAX_ACTION_DEPTH, action_depth_past_bound};

/// The JSON Schema of the envelope [`ResolvedChart::to_json`] writes, layout
/// 1: the text of `schema/resolved-chart.layout-1.schema.json`.
pub const RESOLVED_CHART_SCHEMA: &str =
    include_str!("../../schema/resolved-chart.layout-1.schema.json");

/// The format the envelope names.
const FORMAT: &str = "scxml-ir";

/// The deepest nesting of arrays and objects in a document of layout 1, the
/// envelope counting one: 170 at an action bound of 32.
///
/// - 4 down to an action of the `actions` table: the envelope, `chart`, the
///   table and the action.
/// - 5 for each of the `MAX_ACTION_DEPTH` levels an action may nest below
///   that one, by the deepest way one action holds another: the outer
///   action's `kind`, an `if`'s `else_ifs`, an `ElseIf`, its `actions` and
///   the inner action. The other ways, an `if`'s own `actions`, its
///   `else_actions` and a `foreach`'s `actions`, take 3.
/// - 1 for the `kind` of the deepest action.
/// - 5 for the deepest form inside a kind: a `send`'s `message`, its `event`
///   form, the `params`, a parameter and the parameter's `value`. An `if` at
///   the bound holds only empty lists, 3 deep (`else_ifs`, an `ElseIf`, its
///   `actions`), and every other kind less.
///
/// Every path outside the action table is shallower: the deepest, a history
/// target of a state's `history_default` (the default, its `entry`, the
/// stored `set`, its `history` list and the target, below the envelope,
/// `chart`, the states and the state), ends at 9.
const MAX_JSON_NESTING: usize = 4 + 5 * MAX_ACTION_DEPTH + 1 + 5;

/// The envelope as the writer writes it.
#[derive(Serialize)]
struct Written<'a> {
    format: &'static str,
    layout: u32,
    fingerprint_version: u8,
    fingerprint: Fingerprint,
    chart: &'a ResolvedChart,
}

/// The envelope's members with the chart written back, set beside the
/// members of a text. Only the members are compared, so the header's values
/// are written as null.
#[derive(Serialize)]
struct Echo<'a> {
    format: (),
    layout: (),
    fingerprint_version: (),
    fingerprint: (),
    chart: &'a ResolvedChart,
}

/// The envelope's header: its four fields, read with the chart and every
/// other key passed over as [`IgnoredAny`], so that nothing of the chart is
/// held.
#[derive(Deserialize)]
struct Header {
    format: String,
    layout: u32,
    fingerprint_version: u32,
    fingerprint: Fingerprint,
}

/// The whole envelope, closed: its header, already read, and the chart.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    #[serde(rename = "format")]
    _format: IgnoredAny,
    #[serde(rename = "layout")]
    _layout: IgnoredAny,
    #[serde(rename = "fingerprint_version")]
    _fingerprint_version: IgnoredAny,
    #[serde(rename = "fingerprint")]
    _fingerprint: IgnoredAny,
    chart: ResolvedChart,
}

/// Which reader reads: the checked readers act on the fingerprint version,
/// the unchecked one reads it without acting on it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reader {
    Checked,
    Unchecked,
}

impl ResolvedChart {
    /// Export the IR as a JSON value: the envelope of layout 1, with the
    /// format `"scxml-ir"`, the layout [`IR_LAYOUT`], the
    /// [`FINGERPRINT_VERSION`], the chart's [`fingerprint`](Self::fingerprint)
    /// in [`Fingerprint`]'s hex form, and the chart's fields under `chart`.
    /// The envelope's fields are not part of the fingerprint.
    /// [`RESOLVED_CHART_SCHEMA`] describes the value.
    pub fn to_json(&self) -> Result<serde_json::Value> {
        serde_json::to_value(self.written()).map_err(|e| ScxmlError::Json(serde_message(&e)))
    }

    /// Export the IR as a pretty-printed JSON string: the envelope of
    /// [`to_json`](Self::to_json).
    ///
    /// ```rust
    /// # #[cfg(feature = "json")]
    /// # {
    /// use scxml::{FINGERPRINT_VERSION, ResolvedChart, State, Statechart, resolve};
    ///
    /// let ir = resolve(&Statechart::new("a", vec![State::final_state("a")])).unwrap();
    /// let text = ir.to_json_string().unwrap();
    /// let doc: serde_json::Value = serde_json::from_str(&text).unwrap();
    /// assert_eq!(doc["format"], "scxml-ir");
    /// assert_eq!(doc["fingerprint_version"], FINGERPRINT_VERSION);
    /// assert_eq!(doc["fingerprint"], ir.fingerprint().to_hex());
    /// assert_eq!(ResolvedChart::from_json(&text), Ok(ir));
    /// # }
    /// ```
    pub fn to_json_string(&self) -> Result<String> {
        serde_json::to_string_pretty(&self.written())
            .map_err(|e| ScxmlError::Json(serde_message(&e)))
    }

    /// Read an IR from the envelope [`to_json_string`](Self::to_json_string)
    /// writes, with the checks of [`from_json_with`](Self::from_json_with)
    /// under `ResolveLimits::default()`.
    ///
    /// ```rust
    /// # #[cfg(feature = "json")]
    /// # {
    /// use scxml::resolve::IrError;
    /// use scxml::{ResolvedChart, ScxmlError, State, Statechart, Transition, resolve};
    ///
    /// let mut a = State::atomic("a");
    /// a.transitions.push(Transition::new("go", "b"));
    /// let ir = resolve(&Statechart::new("a", vec![a, State::final_state("b")])).unwrap();
    /// let text = ir.to_json_string().unwrap();
    /// assert_eq!(ResolvedChart::from_json(&text), Ok(ir.clone()));
    ///
    /// // A transition whose stored entry set is not the one its target
    /// // gives is refused by the check, before the fingerprint is compared.
    /// let mut doc: serde_json::Value = serde_json::from_str(&text).unwrap();
    /// doc["chart"]["transitions"][0]["exit_entry"]["entry"] = serde_json::json!([0, 1]);
    /// assert!(matches!(
    ///     ResolvedChart::from_json(&doc.to_string()),
    ///     Err(ScxmlError::Ir(IrError::DerivedMismatch { .. }))
    /// ));
    /// # }
    /// ```
    pub fn from_json(json: &str) -> Result<Self> {
        Self::from_json_with(json, &ResolveLimits::default())
    }

    /// Read an IR from the envelope [`to_json_string`](Self::to_json_string)
    /// writes, under `limits`. It refuses, in this order:
    ///
    /// 1. a text longer than [`max_json_bytes`](ResolveLimits::max_json_bytes),
    ///    before reading it, as [`LimitExceeded`](ScxmlError::LimitExceeded)
    ///    with [`Limit::InputBytes`];
    /// 2. arrays and objects nested deeper than any document of layout 1
    ///    can be (170 levels), found by a scan of the text that keeps no
    ///    stack, as `LimitExceeded` with [`Limit::JsonNesting`];
    /// 3. a text that is not JSON, or whose `format`, `layout`,
    ///    `fingerprint_version` or `fingerprint` is missing or of another
    ///    type, as [`ScxmlError::Json`];
    /// 4. a format other than `"scxml-ir"`, as
    ///    [`IrError::UnknownFormat`];
    /// 5. a layout other than [`IR_LAYOUT`], as [`IrError::UnknownLayout`];
    /// 6. a fingerprint version other than [`FINGERPRINT_VERSION`], as
    ///    [`IrError::UnknownFingerprintVersion`];
    /// 7. any fault of the form of layout 1, as `Json`: a property the
    ///    envelope or the chart does not have, one it has that is missing
    ///    (a nullable one included), a value of another type, a number
    ///    outside its type, and a delay whose `nanos` is above 999,999,999,
    ///    which the constructor of
    ///    [`IsoDuration`](crate::resolve::IsoDuration) refuses as serde reads it;
    /// 8. more states than [`max_states`](ResolveLimits::max_states)
    ///    ([`Limit::States`]) and more transitions than
    ///    [`max_rows`](ResolveLimits::max_rows) ([`Limit::Transitions`]);
    /// 9. an action of the `actions` table nested deeper than
    ///    [`MAX_ACTION_DEPTH`] below the top, the `<finalize>` actions of
    ///    the invocations included, as `LimitExceeded` with
    ///    [`Limit::ActionNesting`];
    /// 10. a chart [`check_with`](Self::check_with) refuses under `limits`,
    ///     by a rule of its structure or of its full tier: a list, a table
    ///     or a derived field that is not the one `resolve` writes from the
    ///     chart's primary fields; or one whose lists take more steps through
    ///     the defaults of history states than
    ///     [`max_history_steps`](ResolveLimits::max_history_steps), as
    ///     `LimitExceeded` with [`Limit::HistorySteps`];
    /// 11. a stated fingerprint that is not the one the chart computes to,
    ///     as [`IrError::FingerprintMismatch`].
    ///
    /// Every [`IrError`] reaches the caller as [`ScxmlError::Ir`].
    ///
    /// ```rust
    /// # #[cfg(feature = "json")]
    /// # {
    /// use scxml::resolve::IrError;
    /// use scxml::{ResolveLimits, ResolvedChart, ScxmlError, State, Statechart, resolve};
    ///
    /// let ir = resolve(&Statechart::new("a", vec![State::final_state("a")])).unwrap();
    /// let text = ir.to_json_string().unwrap();
    /// let limits = ResolveLimits::default();
    /// assert_eq!(ResolvedChart::from_json_with(&text, &limits), Ok(ir));
    ///
    /// // A state renamed by hand: the chart passes the check, and its stated
    /// // fingerprint is no longer the one it computes to.
    /// let edited = text.replace(r#""id": "a""#, r#""id": "b""#);
    /// assert!(matches!(
    ///     ResolvedChart::from_json_with(&edited, &limits),
    ///     Err(ScxmlError::Ir(IrError::FingerprintMismatch { .. }))
    /// ));
    /// # }
    /// ```
    pub fn from_json_with(json: &str, limits: &ResolveLimits) -> Result<Self> {
        if json.len() > limits.max_json_bytes() {
            return Err(ScxmlError::LimitExceeded {
                what: Limit::InputBytes,
                limit: limits.max_json_bytes(),
                actual: json.len(),
            });
        }
        let (stated, chart) = read(json, Reader::Checked)?;
        count(Limit::States, limits.max_states(), chart.states.len())?;
        count(
            Limit::Transitions,
            limits.max_rows(),
            chart.transitions.len(),
        )?;
        bound_actions(&chart)?;
        let most = limits.max_history_steps();
        chart
            .check_within(limits, most)
            .ok_or(ScxmlError::LimitExceeded {
                what: Limit::HistorySteps,
                limit: most,
                actual: most.saturating_add(1),
            })??;
        let computed = chart.fingerprint();
        if stated != computed {
            return Err(IrError::FingerprintMismatch { stated, computed }.into());
        }
        Ok(chart)
    }

    /// Read an IR from the envelope [`to_json_string`](Self::to_json_string)
    /// writes, refusing what steps 2, 3, 4, 5, 7 and 9 of
    /// [`from_json_with`](Self::from_json_with) refuse: the nesting of the
    /// text, a text that is not JSON or whose header is missing a field or
    /// holds one of another type, the format, the layout, the form of
    /// layout 1 and the nesting of actions. It reads the fingerprint version
    /// and the fingerprint without acting on them, applies no bound of a
    /// [`ResolveLimits`] and does not [`check`](Self::check) the chart.
    pub fn from_json_unchecked(json: &str) -> Result<Self> {
        let (_, chart) = read(json, Reader::Unchecked)?;
        bound_actions(&chart)?;
        Ok(chart)
    }

    /// The envelope of this chart, as the writer writes it.
    fn written(&self) -> Written<'_> {
        Written {
            format: FORMAT,
            layout: IR_LAYOUT,
            fingerprint_version: FINGERPRINT_VERSION,
            fingerprint: self.fingerprint(),
            chart: self,
        }
    }
}

/// Steps 2 to 7 of `from_json_with`: the nesting scan, the header and what
/// it names, and the typed pass. Returns the stated fingerprint and the
/// chart.
fn read(json: &str, reader: Reader) -> Result<(Fingerprint, ResolvedChart)> {
    scan(json)?;
    let header: Header = deserialize(json, PhantomData)?;
    if header.format != FORMAT {
        return Err(IrError::UnknownFormat {
            found: header.format,
        }
        .into());
    }
    if header.layout != IR_LAYOUT {
        return Err(IrError::UnknownLayout {
            found: header.layout,
        }
        .into());
    }
    if reader == Reader::Checked && header.fingerprint_version != u32::from(FINGERPRINT_VERSION) {
        return Err(IrError::UnknownFingerprintVersion {
            found: header.fingerprint_version,
        }
        .into());
    }
    let Envelope { chart, .. } = deserialize(json, PhantomData)?;
    if !members_agree(json, &chart)? {
        return Err(ScxmlError::Json(
            "a property of the resolved chart is missing or out of place".into(),
        ));
    }
    Ok((header.fingerprint, chart))
}

/// `json` read by serde through `seed`, with serde_json's recursion limit
/// lifted: the nesting of the text is bounded already, by the scan, or for
/// the chart written back by the text it was read from.
fn deserialize<'de, S: DeserializeSeed<'de>>(json: &'de str, seed: S) -> Result<S::Value> {
    let fault = |e: serde_json::Error| ScxmlError::Json(serde_message(&e));
    let mut deserializer = serde_json::Deserializer::from_str(json);
    deserializer.disable_recursion_limit();
    let value = seed.deserialize(&mut deserializer).map_err(fault)?;
    deserializer.end().map_err(fault)?;
    Ok(value)
}

/// Where a scan of JSON text stands: inside a string, just after a
/// backslash in one, or outside every string.
#[derive(Default)]
struct Lexer {
    in_string: bool,
    escaped: bool,
}

impl Lexer {
    /// Take the next byte; return it when it lies outside every string and
    /// is no quote. The bytes the scan looks for are ASCII, which never
    /// occur inside the encoding of another character.
    fn outside(&mut self, byte: u8) -> Option<u8> {
        if self.in_string {
            if self.escaped {
                self.escaped = false;
            } else if byte == b'\\' {
                self.escaped = true;
            } else if byte == b'"' {
                self.in_string = false;
            }
            None
        } else if byte == b'"' {
            self.in_string = true;
            None
        } else {
            Some(byte)
        }
    }
}

/// Refuse a text whose arrays and objects nest deeper than
/// [`MAX_JSON_NESTING`]. The scan keeps a counter, not a stack. Up to the
/// first fault of the text, its count of open brackets is the nesting serde
/// reaches, so serde never nests deeper than the bound.
fn scan(json: &str) -> Result<()> {
    let mut lexer = Lexer::default();
    let mut depth = 0usize;
    for byte in json.bytes() {
        match lexer.outside(byte) {
            Some(b'[' | b'{') => {
                depth += 1;
                if depth > MAX_JSON_NESTING {
                    return Err(ScxmlError::LimitExceeded {
                        what: Limit::JsonNesting,
                        limit: MAX_JSON_NESTING,
                        actual: depth,
                    });
                }
            }
            Some(b']' | b'}') => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    Ok(())
}

/// Whether `json` holds the members of `chart` as the writer writes them
/// back, no more and no fewer.
///
/// serde fills a member left out with `None` or the field's default, and
/// the form refuses both. serde also reads a unit variant written as an
/// object that holds null (`{"compound": null}` for `"compound"`) and a
/// `"state": null` beside a domain that holds no state, and the chart
/// writes neither back. So the members of the text and of the chart written
/// back are counted by position, and so are the items of their arrays. A
/// position is the way down from the envelope: the name of each member
/// passed, and for each array passed one step to the position its items
/// share, which no member name reaches; array indices are left out.
///
/// At one position every value is read as one type. The writer writes an
/// object where a struct or an enum with content is read, an array where a
/// list or a pair is read and neither at the other's place, so the items of
/// the text and of the chart written back stand at the same positions only
/// where both write arrays. There serde reads each item of the text as one
/// item of the list or the pair, which the chart writes back, so the item
/// counts agree. serde also reads a struct or a tagged enum from an array
/// of its values where the writer writes an object (`["parents_default"]`
/// for `{"kind": "parents_default"}`). Such an array counts its items at a
/// position where the chart written back has none, and an empty one, which
/// serde reads only as a struct whose every field has a default, lacks the
/// members the chart writes back for that struct. Either way the counts
/// differ, so in what follows the text writes an object wherever the writer
/// does.
///
/// Where a struct or an action's kind is read, serde refuses a member the
/// form does not know and one written twice, so there the text can only lack
/// members. Where another enum is read, a member names the variant or holds
/// a domain's state: the text can hold one the chart does not write back,
/// and cannot lack one, since serde refuses a variant without what it holds.
/// Where the targets of a history default are read, serde passes over a
/// member beside the parent's default and refuses a written default that
/// lacks a member or holds one it does not know: there too the text can
/// hold a member the chart does not write back, and cannot lack one. A
/// member left out and a member passed over never meet at one position, so
/// the counts agree at every position exactly when the text holds the
/// chart's members and items.
fn members_agree(json: &str, chart: &ResolvedChart) -> Result<bool> {
    let echo = Echo {
        format: (),
        layout: (),
        fingerprint_version: (),
        fingerprint: (),
        chart,
    };
    let written = serde_json::to_string(&echo).map_err(|e| ScxmlError::Json(serde_message(&e)))?;
    let mut tally = Tally::default();
    deserialize(json, tally.count(1))?;
    // The chart written back nests at most one level deeper than the text:
    // a list the text leaves out is written back empty.
    deserialize(&written, tally.count(-1))?;
    Ok(tally.balanced())
}

/// Object members and array items counted by position. Position 0 is the
/// top; the member `name` of an object at one position lies at the position
/// below it that `name` reaches, and the items of an array at one position
/// lie at a position below it of their own, which no member name reaches.
struct Tally {
    /// The positions below each position, by member name.
    below: Vec<HashMap<String, usize>>,
    /// The position below each position that the items of an array there
    /// lie at, once one is read.
    items: Vec<Option<usize>>,
    /// At each position, the members or items of one text less those of
    /// another.
    members: Vec<isize>,
}

impl Default for Tally {
    fn default() -> Self {
        Self {
            below: vec![HashMap::new()],
            items: vec![None],
            members: vec![0],
        }
    }
}

impl Tally {
    /// A seed that reads a text from the top and counts each of its members
    /// with `sign`.
    fn count(&mut self, sign: isize) -> Count<'_> {
        Count {
            tally: self,
            at: 0,
            sign,
        }
    }

    /// The position the member `name` of an object at `at` lies at, made
    /// when it is new.
    fn below(&mut self, at: usize, name: &str) -> usize {
        if let Some(&next) = self.below.get(at).and_then(|names| names.get(name)) {
            return next;
        }
        let next = self.position();
        if let Some(names) = self.below.get_mut(at) {
            names.insert(name.to_owned(), next);
        }
        next
    }

    /// The position the items of an array at `at` lie at, made when it is
    /// new.
    fn items(&mut self, at: usize) -> usize {
        if let Some(&Some(next)) = self.items.get(at) {
            return next;
        }
        let next = self.position();
        if let Some(items) = self.items.get_mut(at) {
            *items = Some(next);
        }
        next
    }

    /// A new position, with nothing below it and nothing counted.
    fn position(&mut self) -> usize {
        let next = self.members.len();
        self.below.push(HashMap::new());
        self.items.push(None);
        self.members.push(0);
        next
    }

    /// Count one member or item at `at` with `sign`.
    fn add(&mut self, at: usize, sign: isize) {
        if let Some(members) = self.members.get_mut(at) {
            *members += sign;
        }
    }

    /// Whether the two texts hold as many members or items at every
    /// position.
    fn balanced(&self) -> bool {
        self.members.iter().all(|&members| members == 0)
    }
}

/// Reads a value at the position `at` and counts its members into a
/// [`Tally`] with `sign`.
struct Count<'t> {
    tally: &'t mut Tally,
    at: usize,
    sign: isize,
}

impl<'de> DeserializeSeed<'de> for Count<'_> {
    type Value = ();

    fn deserialize<D: de::Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> std::result::Result<(), D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for Count<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a JSON value")
    }

    fn visit_bool<E: de::Error>(self, _: bool) -> std::result::Result<(), E> {
        Ok(())
    }

    fn visit_i64<E: de::Error>(self, _: i64) -> std::result::Result<(), E> {
        Ok(())
    }

    fn visit_u64<E: de::Error>(self, _: u64) -> std::result::Result<(), E> {
        Ok(())
    }

    fn visit_f64<E: de::Error>(self, _: f64) -> std::result::Result<(), E> {
        Ok(())
    }

    fn visit_str<E: de::Error>(self, _: &str) -> std::result::Result<(), E> {
        Ok(())
    }

    fn visit_unit<E: de::Error>(self) -> std::result::Result<(), E> {
        Ok(())
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut items: A) -> std::result::Result<(), A::Error> {
        let Count { tally, at, sign } = self;
        let below = tally.items(at);
        while items
            .next_element_seed(Count {
                tally: &mut *tally,
                at: below,
                sign,
            })?
            .is_some()
        {
            tally.add(below, sign);
        }
        Ok(())
    }

    fn visit_map<A: MapAccess<'de>>(self, mut members: A) -> std::result::Result<(), A::Error> {
        let Count { tally, at, sign } = self;
        while let Some(below) = members.next_key_seed(Name {
            tally: &mut *tally,
            at,
        })? {
            tally.add(below, sign);
            members.next_value_seed(Count {
                tally: &mut *tally,
                at: below,
                sign,
            })?;
        }
        Ok(())
    }
}

/// Reads the name of a member of an object at the position `at`, and gives
/// the position the member lies at.
struct Name<'t> {
    tally: &'t mut Tally,
    at: usize,
}

impl<'de> DeserializeSeed<'de> for Name<'_> {
    type Value = usize;

    fn deserialize<D: de::Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> std::result::Result<usize, D::Error> {
        deserializer.deserialize_str(self)
    }
}

impl<'de> Visitor<'de> for Name<'_> {
    type Value = usize;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a member name")
    }

    fn visit_str<E: de::Error>(self, name: &str) -> std::result::Result<usize, E> {
        Ok(self.tally.below(self.at, name))
    }
}

/// Refuse `actual` items past `limit`.
fn count(what: Limit, limit: usize, actual: usize) -> Result<()> {
    if actual > limit {
        return Err(ScxmlError::LimitExceeded {
            what,
            limit,
            actual,
        });
    }
    Ok(())
}

/// Refuse an action of the table nested deeper than [`MAX_ACTION_DEPTH`]
/// below the top: every entry of the table is a top-level action, the
/// `<finalize>` actions of the invocations among them.
fn bound_actions(chart: &ResolvedChart) -> Result<()> {
    match action_depth_past_bound([chart.actions.as_slice()]) {
        Some(actual) => Err(ScxmlError::LimitExceeded {
            what: Limit::ActionNesting,
            limit: MAX_ACTION_DEPTH,
            actual,
        }),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::members_agree;
    use crate::model::{HistoryKind, State, Statechart};
    use crate::resolve::resolve;

    #[test]
    fn an_array_where_the_writer_writes_an_object_does_not_balance() {
        // `h` writes no transition, so the writer writes its targets as the
        // object `{"kind": "parents_default"}`.
        let p = State::compound(
            "p",
            "a",
            vec![
                State::history("h", HistoryKind::Shallow),
                State::atomic("a"),
            ],
        );
        let chart = resolve(&Statechart::new("p", vec![p])).expect("the chart resolves");
        let mut doc = chart.to_json().expect("the chart writes");
        assert_eq!(
            doc["chart"]["states"][1]["history_default"]["targets"],
            json!({"kind": "parents_default"})
        );
        assert_eq!(
            members_agree(&doc.to_string(), &chart).ok(),
            Some(true),
            "the text as written"
        );
        // The same object as the one item of an array, where the writer
        // writes the object itself.
        doc["chart"]["states"][1]["history_default"]["targets"] =
            json!([{"kind": "parents_default"}]);
        assert_eq!(
            members_agree(&doc.to_string(), &chart).ok(),
            Some(false),
            "{doc}"
        );
    }

    #[test]
    fn an_array_holding_an_item_more_or_fewer_than_the_chart_does_not_balance() {
        let p = State::compound("p", "a", vec![State::atomic("a")]);
        let chart = resolve(&Statechart::new("p", vec![p])).expect("the chart resolves");
        let doc = chart.to_json().expect("the chart writes");
        assert_eq!(doc["chart"]["initial_entry"]["entry"], json!([0, 1]));
        assert_eq!(
            members_agree(&doc.to_string(), &chart).ok(),
            Some(true),
            "the text as written"
        );
        // Each text differs from the chart written back only in how many
        // ids the initial entry holds, and an id holds no member.
        for entry in [json!([0, 1, 1]), json!([0])] {
            let mut text = doc.clone();
            text["chart"]["initial_entry"]["entry"] = entry;
            assert_eq!(
                members_agree(&text.to_string(), &chart).ok(),
                Some(false),
                "{text}"
            );
        }
    }
}
