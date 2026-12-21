//! A stable fingerprint of the resolved IR.
//!
//! The fingerprint is the SHA-256 digest of a canonical byte serialisation that
//! this module defines; it does not depend on `Debug` output, on serde, or on
//! any export format. Two charts have equal fingerprints exactly when their
//! canonical forms are byte-equal, and the canonical form is built only from the
//! fields listed in [`ResolvedChart::canonical_bytes`].

use std::fmt;

use sha2::{Digest, Sha256};

use super::entry_exit::{Domain, ExitEntry};
use super::{
    EventDescriptor, HistoryDefaultEntry, HistoryDefaultTargets, IsoDuration, ResolvedChart,
    ResolvedInvoke, ResolvedTransition,
};
use crate::model::action::{Action, ActionKind};
use crate::model::state::{HistoryKind, StateKind};
use crate::model::transition::TransitionType;
use crate::model::{
    Binding, Content, DataModel, DataValue, DoneData, InvokeData, InvokeSource, Param, ParamValue,
    SendMessage, ValueOrExpr,
};

/// The version of the canonical serialisation, written into its first bytes.
///
/// It changes whenever the canonical bytes of any chart can change: when the
/// byte layout changes, and when `resolve` derives a field of the IR
/// differently from the same chart. So a fingerprint is comparable across
/// releases of this crate exactly when their versions are equal.
///
/// Version 2 keeps the layout of version 1 and holds the transition table in
/// document order, where version 1 held it by source state, so the table
/// records each transition's place among its state's children. The crate
/// refuses a fingerprint, snapshot or JSON envelope of version 1.
pub const FINGERPRINT_VERSION: u8 = 2;

const MAGIC: &[u8] = b"scxml-ir\0";

/// A 256-bit SHA-256 digest of a [`ResolvedChart`]'s canonical form.
///
/// Displays, serialises and parses as 64 lowercase hexadecimal digits, so a
/// fingerprint written to storage reads back as itself; with the `rkyv`
/// feature it archives as its 32 bytes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Fingerprint([u8; 32]);

impl Fingerprint {
    /// The fingerprint whose digest is `bytes`.
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// The raw digest bytes.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// The digest as 64 lowercase hexadecimal digits.
    pub fn to_hex(self) -> String {
        self.to_string()
    }
}

impl From<[u8; 32]> for Fingerprint {
    fn from(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }
}

impl AsRef<[u8]> for Fingerprint {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// A text that is not a fingerprint: anything but exactly 64 lowercase
/// hexadecimal digits.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParseFingerprintError {
    /// The length of the text, in bytes.
    len: usize,
    /// The first byte that is no lowercase hexadecimal digit, with its
    /// position, when the length is right.
    bad: Option<(usize, u8)>,
}

impl fmt::Display for ParseFingerprintError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.bad {
            Some((at, byte)) if byte.is_ascii_graphic() => write!(
                f,
                "a fingerprint is 64 lowercase hexadecimal digits, and '{}' at byte {at} is not one",
                char::from(byte)
            ),
            Some((at, byte)) => write!(
                f,
                "a fingerprint is 64 lowercase hexadecimal digits, and the byte 0x{byte:02x} at {at} is not one"
            ),
            None => write!(
                f,
                "a fingerprint is 64 lowercase hexadecimal digits, not {} bytes",
                self.len
            ),
        }
    }
}

impl std::error::Error for ParseFingerprintError {}

/// The value of a lowercase hexadecimal digit.
fn hex_digit(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    }
}

impl std::str::FromStr for Fingerprint {
    type Err = ParseFingerprintError;

    /// Reads exactly 64 lowercase hexadecimal digits, the form [`Display`](fmt::Display) writes.
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let bytes = text.as_bytes();
        if bytes.len() != 64 {
            return Err(ParseFingerprintError {
                len: bytes.len(),
                bad: None,
            });
        }
        let digit = |at: usize| {
            hex_digit(bytes[at]).ok_or(ParseFingerprintError {
                len: bytes.len(),
                bad: Some((at, bytes[at])),
            })
        };
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = (digit(2 * i)? << 4) | digit(2 * i + 1)?;
        }
        Ok(Self(out))
    }
}

impl TryFrom<&str> for Fingerprint {
    type Error = ParseFingerprintError;

    fn try_from(text: &str) -> Result<Self, Self::Error> {
        text.parse()
    }
}

impl serde::Serialize for Fingerprint {
    /// The 64 lowercase hexadecimal digits.
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> serde::Deserialize<'de> for Fingerprint {
    /// Exactly 64 lowercase hexadecimal digits.
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        text.parse().map_err(serde::de::Error::custom)
    }
}

impl fmt::Display for Fingerprint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in self.0 {
            write!(f, "{b:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Fingerprint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Fingerprint({self})")
    }
}

impl ResolvedChart {
    /// The fingerprint of this chart: SHA-256 over [`canonical_bytes`](Self::canonical_bytes).
    ///
    /// Charts that lower to equal IR have equal fingerprints. The digest is
    /// stable across platforms and across releases of this crate that share a
    /// [`FINGERPRINT_VERSION`].
    ///
    /// ```rust
    /// use scxml::{Fingerprint, State, Statechart, Transition, resolve};
    ///
    /// let mut a = State::atomic("a");
    /// a.transitions.push(Transition::new("go", "b"));
    /// let chart = Statechart::new("a", vec![a, State::final_state("b")]);
    /// let fingerprint = resolve(&chart).unwrap().fingerprint();
    ///
    /// // A chart that lowers to an equal IR has the same fingerprint, and
    /// // one that does not has another.
    /// assert_eq!(resolve(&chart.clone()).unwrap().fingerprint(), fingerprint);
    /// let mut other = chart.clone();
    /// other.states[0].transitions[0].event = Some("stop".into());
    /// assert_ne!(resolve(&other).unwrap().fingerprint(), fingerprint);
    ///
    /// // The hex form is 64 lowercase digits and reads back.
    /// let hex = fingerprint.to_hex();
    /// assert_eq!(hex.len(), 64);
    /// assert_eq!(hex.parse::<Fingerprint>().unwrap(), fingerprint);
    /// ```
    pub fn fingerprint(&self) -> Fingerprint {
        let digest = Sha256::digest(self.canonical_bytes());
        Fingerprint(digest.into())
    }

    /// The canonical byte serialisation that [`fingerprint`](Self::fingerprint) hashes.
    ///
    /// The version byte follows one rule: [`FINGERPRINT_VERSION`] moves
    /// whenever these bytes can change for some chart, whether the layout
    /// below changes or `resolve` derives a field differently.
    ///
    /// Layout, version 2, which is the layout of version 1. Integers are
    /// little-endian; a *count* or a string
    /// length is a `u64`; an *id* (a position in a table) or a number is a
    /// `u32`; a string is its length then its UTF-8 bytes; a list is its count
    /// then its items; an optional value is a `0` byte, or a `1` byte then the
    /// value; an enum is one tag byte then its fields. The stream, in order:
    ///
    /// 1. the magic `scxml-ir\0` and the version byte;
    /// 2. the chart's `name` (an optional string), `binding` (0 early,
    ///    1 late) and `datamodel_language` (an optional string);
    /// 3. the chart's `initial` (ids) and `initial_entry` (an entry set);
    /// 4. the states: a count, then for each state its `id` (a string),
    ///    `kind` (0 atomic, 1 compound, 2 parallel, 3 final, 4 shallow
    ///    history, 5 deep history), `parent` (an optional id), `children`
    ///    (ids), `depth` (a number), `initial` (ids), `default_entry` (an
    ///    optional entry set), `initial_action_ids`, `on_entry_ids`,
    ///    `on_exit_ids` and `transitions` (ids each), `history_default` (an
    ///    optional value: its `targets`, 0 and the written `targets` and
    ///    `action_ids`, ids each, or 1 for the parent's default, then its
    ///    `entry`, 0 and an entry set, 1 for the parent's default entry or
    ///    2 for the substituted child), its `datamodel` (a data model),
    ///    `invoke_ids` (ids) and `donedata` (0 and the params, or 1 and the
    ///    content);
    /// 5. the transitions: a count, then for each its `source` (an id),
    ///    `descriptors` (a count, then each: 0 for `*`, or 1 and the name),
    ///    `guard_id` (an optional id), `targets` (ids), `transition_type`
    ///    (0 external, 1 internal), `action_ids` (ids), `delay` (an optional
    ///    value: the years, months, weeks, days, hours, minutes, seconds and
    ///    nanoseconds, a number each), `quorum` (an optional number) and
    ///    `exit_entry` (an entry set);
    /// 6. `events`, `internal_events` and the guard table (strings each);
    /// 7. the action table: a count, then each action;
    /// 8. the invocation table: a count, then each invocation's `id` and
    ///    `invoke_type` (optional pairs), `source` (0 none, 1 and the `src`
    ///    pair, 2 and the content), `autoforward` (0 or 1), `data` (0 and the
    ///    namelist, strings, or 1 and the params) and `finalize_ids` (ids);
    /// 9. the chart's `datamodel` (a data model) and `script_id` (an
    ///    optional id).
    ///
    /// The parts used above:
    ///
    /// - an *entry set* is the domain (0 targetless, 1 root, 2 and the id of
    ///   the state, 3 and the optional id of the upper domain), the `entry`
    ///   ids, then a count and each history target's id and kind (0 shallow,
    ///   1 deep);
    /// - a *data model* is a count, then each item's id and value (0 none, or
    ///   1 and the expression, 2 and the source, 3 and the inline content);
    /// - a *pair* is 0 and the value, or 1 and the expression; *content* is 0
    ///   and the expression, or 1 and the inline text; *params* are a count,
    ///   then each param's name and 0 and the expression, or 1 and the
    ///   location;
    /// - an *action* is a tag and its fields: 0 raise (`event`); 1 send (the
    ///   message, 0 and the event pair, the namelist and the params, or 1 and
    ///   the content; then `target`, `send_type`, `id` and `delay`, optional
    ///   pairs); 2 assign (`location`, then its value as content); 3 log
    ///   (`label` and `expr`, optional strings); 4 cancel (the `sendid`
    ///   pair); 5 if (`cond`, its actions, a count and each `<elseif>`'s
    ///   `cond` and actions, then the `<else>` actions as an optional list);
    ///   6 foreach (`array`, `item`, the optional `index`, its actions);
    ///   7 script (`content`); 9 custom (`name`, then a count and each
    ///   parameter's name and value). Tag 8 is not used.
    ///
    /// A delay is written as its components, so `PT30M` and `PT0H30M`
    /// fingerprint alike.
    ///
    /// ```rust
    /// use scxml::{FINGERPRINT_VERSION, State, Statechart, resolve};
    ///
    /// let ir = resolve(&Statechart::new("a", vec![State::final_state("a")])).unwrap();
    /// let bytes = ir.canonical_bytes();
    /// // The magic, then the version byte, then the chart's name: none.
    /// assert_eq!(&bytes[..9], b"scxml-ir\0");
    /// assert_eq!(bytes[9], FINGERPRINT_VERSION);
    /// assert_eq!(bytes[10], 0);
    /// ```
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut e = Enc(Vec::new());
        e.0.extend_from_slice(MAGIC);
        e.u8(FINGERPRINT_VERSION);
        e.opt_str(self.name.as_deref());
        e.u8(match self.binding {
            Binding::Early => 0,
            Binding::Late => 1,
        });
        e.opt_str(self.datamodel_language.as_deref());
        e.ids(self.initial.iter().map(|x| x.index()));
        e.sets(&self.initial_entry);
        e.count(self.states.len());
        for s in &self.states {
            e.str(&s.id);
            e.u8(match s.kind {
                StateKind::Atomic => 0,
                StateKind::Compound => 1,
                StateKind::Parallel => 2,
                StateKind::Final => 3,
                StateKind::History(HistoryKind::Shallow) => 4,
                StateKind::History(HistoryKind::Deep) => 5,
            });
            e.opt_id(s.parent.map(|p| p.index()));
            e.ids(s.children.iter().map(|c| c.index()));
            e.u32(s.depth);
            e.ids(s.initial.iter().map(|x| x.index()));
            match &s.default_entry {
                None => e.u8(0),
                Some(entry) => {
                    e.u8(1);
                    e.sets(entry);
                }
            }
            e.ids(s.initial_action_ids.iter().map(|a| a.index()));
            e.ids(s.on_entry_ids.iter().map(|a| a.index()));
            e.ids(s.on_exit_ids.iter().map(|a| a.index()));
            e.ids(s.transitions.iter().map(|t| t.index()));
            match &s.history_default {
                None => e.u8(0),
                Some(d) => {
                    e.u8(1);
                    match &d.targets {
                        HistoryDefaultTargets::Written {
                            targets,
                            action_ids,
                        } => {
                            e.u8(0);
                            e.ids(targets.iter().map(|x| x.index()));
                            e.ids(action_ids.iter().map(|a| a.index()));
                        }
                        HistoryDefaultTargets::ParentsDefault => e.u8(1),
                    }
                    match &d.entry {
                        HistoryDefaultEntry::Stored(entry) => {
                            e.u8(0);
                            e.sets(entry);
                        }
                        HistoryDefaultEntry::ParentsDefault => e.u8(1),
                        HistoryDefaultEntry::SubstitutedChild => e.u8(2),
                    }
                }
            }
            e.data(&s.datamodel);
            e.ids(s.invoke_ids.iter().map(|i| i.index()));
            match &s.donedata {
                DoneData::Params(params) => {
                    e.u8(0);
                    e.params(params);
                }
                DoneData::Content(content) => {
                    e.u8(1);
                    e.content(content);
                }
            }
        }
        e.count(self.transitions.len());
        for t in &self.transitions {
            e.transition(t);
        }
        e.strs(&self.events);
        e.strs(&self.internal_events);
        e.strs(&self.guards);
        e.count(self.actions.len());
        for a in &self.actions {
            e.action(a);
        }
        e.count(self.invokes.len());
        for invoke in &self.invokes {
            e.invoke(invoke);
        }
        e.data(&self.datamodel);
        e.opt_id(self.script_id.map(|a| a.index()));
        e.0
    }
}

struct Enc(Vec<u8>);

impl Enc {
    fn u8(&mut self, v: u8) {
        self.0.push(v);
    }

    fn u32(&mut self, v: u32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    fn count(&mut self, n: usize) {
        self.0.extend_from_slice(&(n as u64).to_le_bytes());
    }

    fn str(&mut self, s: &str) {
        self.count(s.len());
        self.0.extend_from_slice(s.as_bytes());
    }

    fn strs<S: AsRef<str>>(&mut self, v: &[S]) {
        self.count(v.len());
        for s in v {
            self.str(s.as_ref());
        }
    }

    fn opt_str(&mut self, s: Option<&str>) {
        match s {
            None => self.u8(0),
            Some(s) => {
                self.u8(1);
                self.str(s);
            }
        }
    }

    /// A position as a `u32`.
    fn id(&mut self, index: usize) {
        self.u32(u32::try_from(index).unwrap_or(u32::MAX));
    }

    /// A count, then each position.
    fn ids(&mut self, list: impl ExactSizeIterator<Item = usize>) {
        self.count(list.len());
        for index in list {
            self.id(index);
        }
    }

    fn opt_id(&mut self, index: Option<usize>) {
        match index {
            None => self.u8(0),
            Some(index) => {
                self.u8(1);
                self.id(index);
            }
        }
    }

    fn opt_u32(&mut self, v: Option<u32>) {
        match v {
            None => self.u8(0),
            Some(v) => {
                self.u8(1);
                self.u32(v);
            }
        }
    }

    /// A transition: its source, its descriptors (tag 0 for `*`, or tag 1
    /// and the name), the guard id, the targets, the type (0 external, 1
    /// internal), the action ids, the delay, the quorum, and the domain and
    /// entry set.
    fn transition(&mut self, t: &ResolvedTransition) {
        self.id(t.source.index());
        self.count(t.descriptors.len());
        for d in &t.descriptors {
            match d {
                EventDescriptor::Any => self.u8(0),
                EventDescriptor::Prefix(name) => {
                    self.u8(1);
                    self.str(name);
                }
            }
        }
        self.opt_id(t.guard_id.map(|g| g.index()));
        self.ids(t.targets.iter().map(|x| x.index()));
        self.u8(match t.transition_type {
            TransitionType::External => 0,
            TransitionType::Internal => 1,
        });
        self.ids(t.action_ids.iter().map(|a| a.index()));
        match &t.delay {
            None => self.u8(0),
            Some(d) => {
                self.u8(1);
                self.duration(d);
            }
        }
        self.opt_u32(t.quorum);
        self.sets(&t.exit_entry);
    }

    /// A domain and an entry set: the domain tag (0 targetless, 1 root, 2
    /// and the state, 3 and the optional upper domain), the entry list, then
    /// each history target and its kind (0 shallow, 1 deep).
    fn sets(&mut self, ee: &ExitEntry) {
        match &ee.domain {
            Domain::Targetless => self.u8(0),
            Domain::Root => self.u8(1),
            Domain::State(id) => {
                self.u8(2);
                self.id(id.index());
            }
            Domain::ThroughHistory { upper } => {
                self.u8(3);
                self.opt_id(upper.map(|u| u.index()));
            }
        }
        self.ids(ee.entry.iter().map(|x| x.index()));
        self.count(ee.history.len());
        for h in &ee.history {
            self.id(h.state.index());
            self.u8(match h.kind {
                HistoryKind::Shallow => 0,
                HistoryKind::Deep => 1,
            });
        }
    }

    fn duration(&mut self, d: &IsoDuration) {
        for v in [
            d.years(),
            d.months(),
            d.weeks(),
            d.days(),
            d.hours(),
            d.minutes(),
            d.seconds(),
            d.nanos(),
        ] {
            self.u32(v);
        }
    }

    /// A data model: a count, then each item's id and value (`0` for none,
    /// or a tag 1 expression, 2 source, 3 content and the text).
    fn data(&mut self, datamodel: &DataModel) {
        self.count(datamodel.items.len());
        for item in &datamodel.items {
            self.str(&item.id);
            match &item.value {
                None => self.u8(0),
                Some(DataValue::Expr(expr)) => {
                    self.u8(1);
                    self.str(expr);
                }
                Some(DataValue::Src(src)) => {
                    self.u8(2);
                    self.str(src);
                }
                Some(DataValue::Content(content)) => {
                    self.u8(3);
                    self.str(content);
                }
            }
        }
    }

    /// An attribute pair: tag 0 and the value, or tag 1 and the expression.
    fn pair(&mut self, pair: &ValueOrExpr) {
        match pair {
            ValueOrExpr::Value(v) => {
                self.u8(0);
                self.str(v);
            }
            ValueOrExpr::Expr(e) => {
                self.u8(1);
                self.str(e);
            }
        }
    }

    fn opt_pair(&mut self, pair: Option<&ValueOrExpr>) {
        match pair {
            None => self.u8(0),
            Some(pair) => {
                self.u8(1);
                self.pair(pair);
            }
        }
    }

    /// Content: tag 0 and the expression, or tag 1 and the inline text.
    fn content(&mut self, content: &Content) {
        match content {
            Content::Expr(e) => {
                self.u8(0);
                self.str(e);
            }
            Content::Inline(text) => {
                self.u8(1);
                self.str(text);
            }
        }
    }

    /// A count, then each param: its name, then tag 0 and the expression or
    /// tag 1 and the location.
    fn params(&mut self, params: &[Param]) {
        self.count(params.len());
        for p in params {
            self.str(&p.name);
            match &p.value {
                ParamValue::Expr(e) => {
                    self.u8(0);
                    self.str(e);
                }
                ParamValue::Location(l) => {
                    self.u8(1);
                    self.str(l);
                }
            }
        }
    }

    /// An invocation: its id, type and source, autoforward, its data (tag 0
    /// and the namelist, or tag 1 and the params) and its finalize ids.
    fn invoke(&mut self, invoke: &ResolvedInvoke) {
        self.opt_pair(invoke.id.as_ref());
        self.opt_pair(invoke.invoke_type.as_ref());
        match &invoke.source {
            None => self.u8(0),
            Some(InvokeSource::Src(src)) => {
                self.u8(1);
                self.pair(src);
            }
            Some(InvokeSource::Content(content)) => {
                self.u8(2);
                self.content(content);
            }
        }
        self.u8(u8::from(invoke.autoforward));
        match &invoke.data {
            InvokeData::Namelist(names) => {
                self.u8(0);
                self.strs(names);
            }
            InvokeData::Params(params) => {
                self.u8(1);
                self.params(params);
            }
        }
        self.ids(invoke.finalize_ids.iter().map(|a| a.index()));
    }

    /// A count, then each action.
    fn actions(&mut self, list: &[Action]) {
        self.count(list.len());
        for a in list {
            self.action(a);
        }
    }

    fn action(&mut self, a: &Action) {
        match &a.kind {
            ActionKind::Raise { event } => {
                self.u8(0);
                self.str(event);
            }
            ActionKind::Send {
                message,
                target,
                send_type,
                id,
                delay,
            } => {
                self.u8(1);
                match message {
                    SendMessage::Event {
                        event,
                        namelist,
                        params,
                    } => {
                        self.u8(0);
                        self.pair(event);
                        self.strs(namelist);
                        self.params(params);
                    }
                    SendMessage::Content(content) => {
                        self.u8(1);
                        self.content(content);
                    }
                }
                self.opt_pair(target.as_ref());
                self.opt_pair(send_type.as_ref());
                self.opt_pair(id.as_ref());
                self.opt_pair(delay.as_ref());
            }
            ActionKind::Assign { location, value } => {
                self.u8(2);
                self.str(location);
                self.content(value);
            }
            ActionKind::Log { label, expr } => {
                self.u8(3);
                self.opt_str(label.as_deref());
                self.opt_str(expr.as_deref());
            }
            ActionKind::Cancel { sendid } => {
                self.u8(4);
                self.pair(sendid);
            }
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            } => {
                self.u8(5);
                self.str(cond);
                self.actions(actions);
                self.count(else_ifs.len());
                for branch in else_ifs {
                    self.str(&branch.cond);
                    self.actions(&branch.actions);
                }
                match else_actions {
                    None => self.u8(0),
                    Some(list) => {
                        self.u8(1);
                        self.actions(list);
                    }
                }
            }
            ActionKind::Foreach {
                array,
                item,
                index,
                actions,
            } => {
                self.u8(6);
                self.str(array);
                self.str(item);
                self.opt_str(index.as_deref());
                self.count(actions.len());
                for x in actions {
                    self.action(x);
                }
            }
            ActionKind::Script { content } => {
                self.u8(7);
                self.str(content);
            }
            ActionKind::Custom { name, params } => {
                self.u8(9);
                self.str(name);
                self.count(params.len());
                for (k, v) in params {
                    self.str(k);
                    self.str(v);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::resolve::StateId;
    use crate::{State, Statechart, Transition, resolve};

    fn chart() -> ResolvedChart {
        let mut a = State::atomic("a");
        a.transitions.push(Transition::new("go", "b"));
        resolve(&Statechart::new("a", vec![a, State::final_state("b")])).unwrap()
    }

    #[test]
    fn fingerprint_hex_round_trips() {
        let fingerprint = chart().fingerprint();
        let hex = fingerprint.to_hex();
        assert_eq!(hex.len(), 64);
        assert_eq!(hex.parse::<Fingerprint>(), Ok(fingerprint));
        assert_eq!(Fingerprint::try_from(hex.as_str()), Ok(fingerprint));
        assert_eq!(
            Fingerprint::from_bytes(*fingerprint.as_bytes()),
            fingerprint
        );
        assert_eq!(Fingerprint::from(*fingerprint.as_bytes()), fingerprint);
        assert_eq!(fingerprint.as_ref(), fingerprint.as_bytes().as_slice());
        for bad in [
            hex.to_uppercase(),
            hex[..63].to_string(),
            format!("{hex}0"),
            format!("g{}", &hex[1..]),
            String::new(),
        ] {
            let err = bad.parse::<Fingerprint>().unwrap_err();
            assert!(err.to_string().starts_with("a fingerprint is"), "{err}");
        }
    }

    #[test]
    fn sha256_of_the_empty_input_matches_the_published_vector() {
        // FIPS 180-4 test vector, so the dependency is the algorithm we claim.
        let d = Fingerprint(Sha256::digest(b"").into());
        assert_eq!(
            d.to_hex(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }

    #[test]
    fn equal_charts_fingerprint_equal_and_a_change_moves_it() {
        let a = chart();
        assert_eq!(a.fingerprint(), chart().fingerprint());
        let mut b = chart();
        b.transitions[0].quorum = Some(2);
        assert_ne!(a.fingerprint(), b.fingerprint());
        assert_eq!(a.fingerprint().to_hex().len(), 64);
    }

    #[test]
    fn through_history_has_its_own_tag() {
        let with = |domain: Domain| {
            let mut c = chart();
            c.transitions[0].exit_entry.domain = domain;
            c.canonical_bytes()
        };
        let a = StateId::new(0);
        let encoded = [
            with(Domain::Targetless),
            with(Domain::Root),
            with(Domain::State(a)),
            with(Domain::ThroughHistory { upper: None }),
            with(Domain::ThroughHistory { upper: Some(a) }),
        ];
        for (i, x) in encoded.iter().enumerate() {
            for y in &encoded[i + 1..] {
                assert_ne!(x, y);
            }
        }
    }

    #[test]
    fn canonical_bytes_start_with_magic_and_version() {
        let bytes = chart().canonical_bytes();
        assert_eq!(&bytes[..MAGIC.len()], MAGIC);
        assert_eq!(bytes[MAGIC.len()], FINGERPRINT_VERSION);
    }
}
