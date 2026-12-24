//! An open document: its text, what the library finds in it, and where it
//! names each state.

use crate::code;
use crate::protocol::{ERROR, Failure, INFORMATION, WARNING};
use crate::text::Text;
use scxml::model::{HistoryKind, State, StateKind, Transition};
use scxml::resolve::{EventDescriptor, StateId};
use scxml::sanitize::{InputLimits, check_draft};
use scxml::{Diagnosis, Located, ScxmlError, Statechart, XmlOptions, diagnose};
use std::collections::HashMap;
use std::ops::Range;

/// The most diagnostics listed for a document; one more says how many are
/// not.
const MAX_DIAGNOSTICS: usize = 1000;
/// The most transitions a hover lists, and the most characters of a text.
const MAX_LISTED: usize = 40;
const MAX_SHOWN: usize = 120;
/// How the event descriptor of a state's completion starts.
const DONE: &str = "done.state.";

/// What a document is found to be.
pub struct Document {
    pub text: Text,
    found: Diagnosis,
}

/// A diagnostic, in bytes of the text.
pub struct Finding {
    pub severity: u8,
    pub code: &'static str,
    pub message: String,
    pub range: Range<usize>,
    /// The index of the innermost state around the start of the range.
    pub state: Option<usize>,
}

/// How many findings stand in a state or below it.
#[derive(Default, Clone, Copy, PartialEq, Eq)]
pub struct Tally {
    errors: usize,
    warnings: usize,
    /// Whether the library left errors out of its list, which may be in the
    /// state too.
    partial: bool,
}

impl Tally {
    /// The count of each severity that has one, the gravest first, `None`
    /// when there is no finding. A count of errors that may be more says so.
    pub fn text(self) -> Option<String> {
        let count = |count: usize, what: &str| match count {
            0 => None,
            1 => Some(format!("1 {what}")),
            _ => Some(format!("{count} {what}s")),
        };
        let errors = match count(self.errors, "error") {
            Some(errors) if self.partial => Some(format!("at least {errors}")),
            None if self.partial => Some("errors not counted".to_string()),
            errors => errors,
        };
        let counts = [errors, count(self.warnings, "warning")];
        let counts: Vec<_> = counts.into_iter().flatten().collect();
        (!counts.is_empty()).then(|| counts.join(", "))
    }
}

/// A place where the document writes the id of a state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mention {
    pub id: String,
    /// The range of the id as written.
    pub range: Range<usize>,
    /// Whether it is the `id` of a state, not a reference to one.
    pub defines: bool,
    /// What a new id is written between: nothing, unless the range holds
    /// more than the id.
    around: (&'static str, &'static str),
}

/// A state with its place in the chart.
pub struct Entry<'d> {
    pub state: &'d State,
    /// The place of its parent in the list, `None` at the top.
    pub parent: Option<usize>,
}

/// The new text of each mention of a state, and what a rename leaves.
#[derive(Debug, PartialEq, Eq)]
pub struct Rename {
    pub edits: Vec<(Range<usize>, String)>,
    /// The lines, from 1, that still name the state: in `In('id')`, or in an
    /// event `done.state.id` of a raise or an expression, which the server
    /// does not change.
    pub unread: Vec<usize>,
}

/// The limits of the library's untrusted entries, for every document.
fn limits() -> InputLimits {
    InputLimits::default()
}

impl Document {
    pub fn new(text: String) -> Self {
        let found = diagnose(&text, &XmlOptions::untrusted(limits()));
        Self {
            text: Text::new(text),
            found,
        }
    }

    /// The errors and warnings, in the library's order and its own words, up
    /// to the bound of a list.
    pub fn findings(&self) -> Vec<Finding> {
        let mut all = self.every_finding();
        let mut left = all.len().saturating_sub(MAX_DIAGNOSTICS);
        // The entry that closes the library's list stands for several.
        if let Some((at, omitted)) = self.omitted()
            && at >= MAX_DIAGNOSTICS
        {
            left += omitted - 1;
        }
        if left > 0 {
            all.truncate(MAX_DIAGNOSTICS);
            all.push(Finding {
                severity: INFORMATION,
                code: code::OMITTED,
                message: format!("{left} more diagnostics are not listed"),
                range: 0..0,
                state: None,
            });
        }
        all
    }

    /// The place among the errors of the entry that closes a list at its
    /// bound, and how many errors it stands for.
    fn omitted(&self) -> Option<(usize, usize)> {
        let mut errors = self.found.errors.iter().enumerate();
        errors.find_map(|(at, error)| match error.item {
            ScxmlError::ErrorsOmitted { omitted, .. } => Some((at, omitted.max(1))),
            _ => None,
        })
    }

    /// Every error and warning.
    fn every_finding(&self) -> Vec<Finding> {
        let found = &self.found;
        let errors = found.errors.iter().map(|error| {
            let code = code::of_error(&error.item);
            self.finding(ERROR, code, error.item.to_string(), error.span.range())
        });
        let warnings = found.warnings.iter().map(|warning| {
            let code = code::of_warning(&warning.item);
            self.finding(
                WARNING,
                code,
                warning.item.to_string(),
                warning.span.range(),
            )
        });
        errors.chain(self.draft()).chain(warnings).collect()
    }

    fn finding(
        &self,
        severity: u8,
        code: &'static str,
        message: String,
        range: Range<usize>,
    ) -> Finding {
        let state = self.found.spans.state_at(range.start);
        Finding {
            severity,
            code,
            message,
            range,
            state: state.map(StateId::index),
        }
    }

    /// The findings in or below each of `states`, the document's, by index.
    pub fn tallies(&self, states: &[Entry<'_>]) -> Vec<Tally> {
        let none = Tally {
            partial: self.omitted().is_some(),
            ..Tally::default()
        };
        let mut tallies = vec![none; states.len()];
        for finding in self.every_finding() {
            if let Some(tally) = finding.state.and_then(|state| tallies.get_mut(state)) {
                match finding.severity {
                    ERROR => tally.errors += 1,
                    _ => tally.warnings += 1,
                }
            }
        }
        // A parent stands before its children.
        for (index, entry) in states.iter().enumerate().rev() {
            let own = tallies.get(index).copied().unwrap_or_default();
            if let Some(parent) = entry.parent.and_then(|parent| tallies.get_mut(parent)) {
                parent.errors += own.errors;
                parent.warnings += own.warnings;
            }
        }
        tallies
    }

    /// What the library's check of a chart from an untrusted source refuses
    /// beyond what the reader and the rules do: a text over its bound. The
    /// chart is valid SCXML, so it is a warning.
    fn draft(&self) -> Option<Finding> {
        let error = check_draft(self.found.chart.as_ref()?, &limits()).err()?;
        if self.found.errors.iter().any(|known| known.item == error) {
            return None;
        }
        let span = self.found.spans.span_of(&error);
        let range = span.map_or(0..0, |span| span.range());
        Some(self.finding(WARNING, code::of_error(&error), error.to_string(), range))
    }

    /// The states in document order, each at the index of its `StateId`.
    pub fn states(&self) -> Vec<Entry<'_>> {
        let mut entries = Vec::new();
        let tops = self.found.chart.iter().flat_map(|chart| &chart.states);
        let mut open: Vec<_> = tops.map(|state| (state, None)).collect();
        open.reverse();
        while let Some((state, parent)) = open.pop() {
            let at = entries.len();
            entries.push(Entry { state, parent });
            open.extend(state.children.iter().rev().map(|child| (child, Some(at))));
        }
        entries
    }

    /// The range of the whole element of the state at `index`, and that of
    /// its id, or of its start tag when it has none.
    pub fn state_ranges(&self, index: usize) -> Option<(Range<usize>, Range<usize>)> {
        let spans = &self.found.spans;
        let id = state_id(index)?;
        let element = spans.state_element(id)?.range();
        let name = spans.state_name(id).or_else(|| spans.state(id))?.range();
        // The protocol asks for the second inside the first.
        let inside = element.start <= name.start && name.end <= element.end;
        let name = if inside { name } else { element.clone() };
        Some((element, name))
    }

    /// Every place that writes the id of a state, in document order: the
    /// states' own, each `initial`, the targets of transitions, those of
    /// `<initial>` and of a history's default among them, and the event
    /// `done.state.<id>` of a state that is there.
    pub fn mentions(&self) -> Vec<Mention> {
        let spans = &self.found.spans;
        let states = self.states();
        let own = states.iter().enumerate().filter_map(|(index, entry)| {
            let range = spans.state_name(state_id(index)?)?.range();
            let written = self.text.slice(range.clone());
            let empty = entry.state.id != written && is_empty_id(written);
            Some(Mention {
                id: entry.state.id.to_string(),
                range,
                defines: true,
                around: if empty { ("id=\"", "\"") } else { ("", "") },
            })
        });
        let references = spans.references().map(|reference| Mention {
            id: reference.id.to_string(),
            range: reference.span.range(),
            defines: false,
            around: ("", ""),
        });
        let events = spans
            .event_descriptors()
            .filter_map(|(event, span)| self.completed(event, span.range()));
        let mut all: Vec<_> = own.chain(references).chain(events).collect();
        all.sort_by_key(|mention| mention.range.start);
        all
    }

    /// The mention of a state in the descriptor `event`, when it is that of
    /// the state's completion.
    fn completed(&self, event: &str, range: Range<usize>) -> Option<Mention> {
        let rest = event.strip_prefix(DONE)?;
        let (id, after) = ["", ".*", "."].into_iter().find_map(|after| {
            let id = rest.strip_suffix(after)?;
            self.found.spans.state_id(id).map(|_| (id, after))
        })?;
        // Written plainly, the id is a part of the descriptor; written with
        // references to characters, the descriptor is replaced as a whole.
        let plain = self.text.slice(range.clone()) == event;
        let start = range.start + DONE.len();
        Some(Mention {
            id: id.to_string(),
            range: if plain {
                start..start + id.len()
            } else {
                range
            },
            defines: false,
            around: if plain { ("", "") } else { (DONE, after) },
        })
    }

    /// The mention at byte `offset`, its end included: a cursor stands
    /// between two characters.
    pub fn mention_at(&self, offset: usize) -> Option<Mention> {
        let touches =
            |mention: &Mention| (mention.range.start..=mention.range.end).contains(&offset);
        self.mentions().into_iter().find(touches)
    }

    /// The edits that give the state `old` the id `new`, or why there are none.
    pub fn rename(&self, old: &str, new: &str) -> Result<Rename, Failure> {
        let states = self.states();
        let named = |id: &str| states.iter().filter(|entry| entry.state.id == id).count();
        match named(old) {
            0 => {
                return Err(Failure::refused(format!(
                    "no state has the id '{}'",
                    shown(old)
                )));
            }
            1 => {}
            several => {
                return Err(Failure::refused(format!(
                    "{several} states have the id '{}', and a reference does not say which it means",
                    shown(old)
                )));
            }
        }
        if !self.found.complete {
            return Err(Failure::refused(
                "a part of the document is not read, and it may refer to the state: correct its errors first",
            ));
        }
        // The library's own rule for an id, in its own words.
        let probe = Statechart::new(new, vec![State::final_state(new)]);
        if let Err(error) = scxml::validate(&probe) {
            return Err(Failure::refused(error.to_string()));
        }
        if new != old && named(new) > 0 {
            return Err(Failure::refused(format!(
                "a state already has the id '{}'",
                shown(new)
            )));
        }
        let mentions = self.mentions();
        if new != old && mentions.iter().any(|mention| mention.id == new) {
            return Err(Failure::refused(format!(
                "the chart already refers to '{}', which would name the renamed state",
                shown(new)
            )));
        }
        let edits: Vec<_> = mentions
            .into_iter()
            .filter(|mention| mention.id == old)
            .map(|mention| {
                let (before, after) = mention.around;
                (mention.range, format!("{before}{new}{after}"))
            })
            .collect();
        if new != old
            && let Some((line, event)) = self.changed_completion(old, new)
        {
            return Err(Failure::refused(format!(
                "the event '{}' in line {line} would no longer take the completion of the same states",
                shown(event)
            )));
        }
        let mut renamed = String::new();
        let mut from = 0;
        for (range, text) in &edits {
            renamed.push_str(self.text.slice(from..range.start));
            renamed.push_str(text);
            from = range.end;
        }
        renamed.push_str(self.text.slice(from..self.text.as_str().len()));
        // What the rules above do not foresee: the renamed document may not
        // have an error this one has not.
        let after = Self::new(renamed);
        if let Some(error) = new_error(&self.found.errors, &after.found.errors) {
            return Err(Failure::refused(format!(
                "the rename makes an error in the chart: {}",
                error.item
            )));
        }
        Ok(Rename {
            edits,
            unread: if new == old {
                Vec::new()
            } else {
                self.unread(old)
            },
        })
    }

    /// The line, from 1, and the text of an event descriptor that would take
    /// the completion of a state it does not take now, or no longer take one
    /// it takes, when the state `old` is renamed to `new`: a descriptor takes
    /// each event that goes on after it (`done.state.a` that of `a.b`).
    fn changed_completion(&self, old: &str, new: &str) -> Option<(usize, &str)> {
        let takes = |descriptor: &str, id: &str| {
            let descriptor = EventDescriptor::parse(descriptor);
            descriptor.is_some_and(|descriptor| descriptor.matches(&format!("{DONE}{id}")))
        };
        let completed: Vec<&str> = self
            .states()
            .into_iter()
            .filter(|entry| matches!(entry.state.kind, StateKind::Compound | StateKind::Parallel))
            .map(|entry| entry.state.id.as_str())
            .collect();
        let raised = completed.contains(&old);
        // A descriptor of the state itself is rewritten, and then takes the
        // completions of the states its new name begins.
        let (was, is) = (format!("{DONE}{old}"), format!("{DONE}{new}"));
        let others = completed
            .iter()
            .any(|id| *id != old && takes(&was, id) != takes(&is, id));
        self.found
            .spans
            .event_descriptors()
            .find(|(event, span)| {
                let own = self.completed(event, span.range());
                if own.is_some_and(|mention| mention.id == old) {
                    return others;
                }
                raised && takes(event, old) != takes(event, new)
            })
            .map(|(event, span)| (span.line, event))
    }

    /// The lines, from 1, that name the state `id` where the server does not
    /// change it: in the predicate `In('id')` of the Recommendation's
    /// expressions, and in an event `done.state.id` that is no transition's.
    fn unread(&self, id: &str) -> Vec<usize> {
        let (plain, places) = decoded(self.text.as_str());
        let before = |at: usize| plain.get(..at).and_then(|text| text.chars().next_back());
        let after = |at: usize| plain.get(at..).unwrap_or_default();
        let is_name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '-' | ':');
        let predicates = plain.match_indices("In").filter(|(at, call)| {
            if before(*at).is_some_and(|c| c.is_alphanumeric() || c == '_') {
                return false;
            }
            let argument = after(at + call.len()).trim_start().strip_prefix('(');
            let argument = argument.unwrap_or_default().trim_start();
            ['\'', '"', '`'].into_iter().any(|quote| {
                let rest = argument.strip_prefix(quote);
                let rest = rest.and_then(|rest| rest.strip_prefix(id));
                rest.is_some_and(|rest| rest.starts_with(quote))
            })
        });
        let taken: Vec<_> = self.found.spans.event_descriptors().collect();
        let completion = format!("{DONE}{id}");
        let events = plain.match_indices(&completion).filter(|(at, event)| {
            let place = places.get(*at).copied().unwrap_or_default();
            let next = taken.partition_point(|(_, span)| span.end.offset <= place);
            let of_transition = taken
                .get(next)
                .is_some_and(|(_, span)| span.offset <= place);
            let starts = !before(*at).is_some_and(|c| is_name(c) || c == '.');
            let ends = !after(at + event.len()).starts_with(is_name);
            starts && ends && !of_transition
        });
        let line = |at: usize| places.get(at).map(|at| self.text.position(*at).line + 1);
        let mut lines: Vec<_> = predicates
            .chain(events)
            .filter_map(|(at, _)| line(at))
            .collect();
        lines.sort_unstable();
        lines.dedup();
        lines
    }

    /// What the state at byte `offset` is, with the range that names it: the
    /// state an id there names, or the one whose start tag is there.
    pub fn describe(&self, offset: usize) -> Option<(Range<usize>, String)> {
        let states = self.states();
        if let Some(mention) = self.mention_at(offset) {
            let index = self.found.spans.state_id(&mention.id)?.index();
            return Some((mention.range, description(&states, index)?));
        }
        let spans = &self.found.spans;
        (0..states.len()).find_map(|index| {
            let tag = spans.state(state_id(index)?)?.range();
            tag.contains(&offset).then_some(())?;
            Some((tag, description(&states, index)?))
        })
    }
}

/// Whether `written`, the range of a state's id, is an `id` attribute with
/// nothing in it, which is its range then.
fn is_empty_id(written: &str) -> bool {
    let value = written
        .strip_prefix("id")
        .and_then(|rest| rest.trim_start().strip_prefix('='));
    value.is_some_and(|value| matches!(value.trim_start(), "\"\"" | "''"))
}

/// An error of `after` of a kind that `before` has fewer of: one that names
/// a renamed state is not equal to the one it was.
fn new_error<'e>(
    before: &[Located<ScxmlError>],
    after: &'e [Located<ScxmlError>],
) -> Option<&'e Located<ScxmlError>> {
    // The entry that closes a list at its bound stands for those left out.
    let stands_for = |error: &Located<ScxmlError>| match error.item {
        ScxmlError::ErrorsOmitted { omitted, .. } => omitted,
        _ => 1,
    };
    let mut known: HashMap<&str, usize> = HashMap::new();
    for error in before {
        *known.entry(code::of_error(&error.item)).or_default() += stands_for(error);
    }
    let mut more: HashMap<&str, usize> = HashMap::new();
    let mut of_new_kind = after.iter().filter(|error| {
        let kind = code::of_error(&error.item);
        let count = more.entry(kind).or_default();
        *count += stands_for(error);
        *count > known.get(kind).copied().unwrap_or_default()
    });
    // The last of the kind; one that was not there before says more.
    let last = of_new_kind.next()?;
    let kind = code::of_error(&last.item);
    let is_new = |error: &&Located<ScxmlError>| {
        code::of_error(&error.item) == kind && before.iter().all(|known| known.item != error.item)
    };
    after.iter().find(is_new).or(Some(last))
}

/// `text` with its references to characters replaced, and for each byte of
/// that the place in `text` it comes from.
fn decoded(text: &str) -> (String, Vec<usize>) {
    let mut plain = String::with_capacity(text.len());
    let mut places = Vec::with_capacity(text.len());
    let mut at = 0;
    while let Some(rest) = text.get(at..).filter(|rest| !rest.is_empty()) {
        let written = rest.chars().next().unwrap_or_default();
        let (c, length) = character_reference(rest).unwrap_or((written, written.len_utf8()));
        plain.push(c);
        places.resize(plain.len(), at);
        at += length;
    }
    (plain, places)
}

/// The character the reference at the start of `text` stands for, and the
/// length of the reference.
fn character_reference(text: &str) -> Option<(char, usize)> {
    /// No reference to a character needs more, but for leading zeros.
    const LONGEST: usize = 16;
    let rest = text.strip_prefix('&')?;
    let end = rest.bytes().take(LONGEST).position(|byte| byte == b';')?;
    let name = rest.get(..end)?;
    let c = match name {
        "lt" => '<',
        "gt" => '>',
        "amp" => '&',
        "apos" => '\'',
        "quot" => '"',
        _ => {
            let number = name.strip_prefix('#')?;
            let code = match number.strip_prefix('x') {
                Some(hex) => u32::from_str_radix(hex, 16),
                None => number.parse(),
            };
            char::from_u32(code.ok()?)?
        }
    };
    Some((c, end + 2))
}

fn state_id(index: usize) -> Option<StateId> {
    u32::try_from(index).ok().map(StateId::new)
}

/// A text of the document on one line and no longer than a hover shows.
pub fn shown(text: &str) -> String {
    let mut line: String = text
        .chars()
        .take(MAX_SHOWN)
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    if text.chars().nth(MAX_SHOWN).is_some() {
        line.push('…');
    }
    line
}

/// What kind of state it is, in the words of the Recommendation.
pub fn kind(state: &State) -> &'static str {
    match state.kind {
        StateKind::Atomic => "state",
        StateKind::Compound => "compound state",
        StateKind::Parallel => "parallel state",
        StateKind::Final => "final state",
        StateKind::History(HistoryKind::Shallow) => "shallow history",
        StateKind::History(HistoryKind::Deep) => "deep history",
    }
}

/// What a hover says of the state at `index`: its kind, its default entry
/// and the events it takes, its ancestors' after its own.
fn description(states: &[Entry<'_>], index: usize) -> Option<String> {
    let entry = states.get(index)?;
    let state = entry.state;
    let mut text = format!("{} {}", kind(state), shown(&state.id));
    if let Some(parent) = entry.parent.and_then(|parent| states.get(parent)) {
        text.push_str(&format!(", in {}", shown(&parent.state.id)));
    }
    let entered = default_entry(state);
    if !entered.is_empty() {
        text.push_str(&format!("\nDefault entry: {}", shown(&entered.join(", "))));
    }
    if matches!(state.kind, StateKind::History(_)) {
        return Some(text);
    }
    let mut taken = Vec::new();
    let mut holder = Some(index);
    while let Some(entry) = holder.and_then(|holder| states.get(holder)) {
        let from = (holder != Some(index)).then_some(&entry.state.id);
        taken.extend(entry.state.transitions.iter().map(|taken| (taken, from)));
        holder = entry.parent;
    }
    if taken.is_empty() {
        text.push_str("\nEvents: none");
        return Some(text);
    }
    text.push_str("\nEvents:");
    for (transition, from) in taken.iter().take(MAX_LISTED) {
        text.push_str(&format!("\n  {}", event_line(transition)));
        if let Some(from) = from {
            text.push_str(&format!(" (from {})", shown(from)));
        }
    }
    let left = taken.len().saturating_sub(MAX_LISTED);
    if left > 0 {
        text.push_str(&format!("\n  and {left} more"));
    }
    Some(text)
}

/// The states entered with `state` when a transition names it alone: its
/// `initial`, or its first child that is no history state; every region of a
/// parallel state; the default of a history state.
fn default_entry(state: &State) -> Vec<&str> {
    let entered = |child: &&State| !matches!(child.kind, StateKind::History(_));
    match state.kind {
        StateKind::Compound if !state.initial.is_empty() => {
            state.initial.iter().map(|id| id.as_str()).collect()
        }
        StateKind::Compound => {
            let first = state.children.iter().find(entered);
            first.map(|child| child.id.as_str()).into_iter().collect()
        }
        StateKind::Parallel => {
            let regions = state.children.iter().filter(entered);
            regions.map(|child| child.id.as_str()).collect()
        }
        StateKind::History(_) => {
            let default = state
                .transitions
                .iter()
                .flat_map(|default| &default.targets);
            default.map(|id| id.as_str()).collect()
        }
        StateKind::Atomic | StateKind::Final => Vec::new(),
    }
}

/// A transition on one line: its event, its condition and its targets.
fn event_line(transition: &Transition) -> String {
    let event = transition.event.as_deref();
    let mut line = event.map_or_else(|| "(no event)".to_string(), shown);
    if let Some(guard) = &transition.guard {
        line.push_str(&format!(" [{}]", shown(guard)));
    }
    if !transition.targets.is_empty() {
        line.push_str(&format!(" → {}", shown(&transition.targets.join(", "))));
    }
    line
}

#[cfg(test)]
mod tests {
    use super::*;

    const CHART: &str = "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" initial=\"a\"><state id=\"a\" initial=\"b\">\
<onentry><raise event=\"é😀\"/></onentry><transition event=\"done.state.a x\" cond=\"In('b') &amp;&amp; In(&quot;b&quot;)\" target=\"c d\"/>\
<state id=\"b\"/></state><parallel id=\"p\"><state id=\"c\"/><state id=\"d\"><history id=\"h\"><transition target=\"e\"/></history><final id=\"e\"/></state></parallel></scxml>";

    /// Every answer for `text` at every place: none may fail, and each range
    /// must be one of the text.
    fn ask_everything(text: &str) {
        let document = Document::new(text.to_string());
        let whole = |range: &Range<usize>| assert!(text.get(range.clone()).is_some(), "{range:?}");
        for found in document.findings() {
            whole(&found.range);
        }
        for index in 0..document.states().len() {
            let (element, name) = document.state_ranges(index).unwrap();
            whole(&element);
            whole(&name);
        }
        for mention in document.mentions() {
            whole(&mention.range);
            document.mention_at(mention.range.start).unwrap();
            if mention.defines
                && let Ok(rename) = document.rename(&mention.id, "zz")
            {
                assert!(!rename.edits.is_empty());
            }
        }
        for offset in (0..=text.len()).step_by(7) {
            document.describe(offset);
        }
        let places = (0..=text.len()).step_by(7);
        for offset in places.filter(|at| text.is_char_boundary(*at)) {
            if let Some(offer) = crate::complete::offer(text, offset) {
                whole(&offer.word);
                assert!(offer.word.start <= offset && offset <= offer.word.end);
            }
        }
    }

    #[test]
    fn a_document_cut_or_damaged_anywhere_has_answers() {
        for (at, c) in CHART.char_indices() {
            ask_everything(&CHART[..at]);
            for with in ["", "\"", "<", "&", "漢"] {
                let rest = &CHART[at + c.len_utf8()..];
                ask_everything(&format!("{}{with}{rest}", &CHART[..at]));
            }
        }
    }

    #[test]
    fn an_id_written_with_references_is_renamed_whole() {
        let text = CHART
            .replace("done.state.a", "done&#46;state.a.*")
            .replace("initial=\"a\"", "initial=\"&#97;\"");
        let document = Document::new(text);
        let rename = document.rename("a", "n").unwrap();
        let new: Vec<_> = rename.edits.iter().map(|(_, new)| new.as_str()).collect();
        assert_eq!(new, ["n", "n", "done.state.n.*"]);
    }

    #[test]
    fn a_predicate_is_found_however_it_is_quoted() {
        let text = "In('a')\nIn(\"a\") xIn('a') In('ab')\nIn( &apos;a&apos;)\nIn(a)";
        let document = Document::new(text.to_string());
        assert_eq!(document.unread("a"), [1, 2, 3]);
    }

    #[test]
    fn a_long_list_of_events_is_cut() {
        let events = "<transition event=\"e\"/>".repeat(45);
        let text = CHART.replace(
            "<state id=\"b\"/>",
            &format!("<state id=\"b\">{events}</state>"),
        );
        let at = text.find("id=\"b\"").unwrap();
        let (_, hover) = Document::new(text).describe(at).unwrap();
        assert!(hover.ends_with("  and 6 more"), "{hover}");
        assert_eq!(shown(&"x\n".repeat(100)).chars().count(), MAX_SHOWN + 1);
    }

    #[test]
    fn a_text_over_the_bound_of_a_draft_is_a_warning() {
        let long = "x".repeat(5_000);
        let text = CHART.replace("In('b')", &long);
        let found = Document::new(text.clone()).findings();
        let found = found.iter().find(|found| found.code == "unsafe-identifier");
        let found = found.unwrap();
        assert_eq!(found.severity, WARNING);
        assert!(text[found.range.clone()].starts_with(&long));
    }

    fn chart(body: &str) -> Document {
        Document::new(format!(
            "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\">{body}</scxml>"
        ))
    }

    #[track_caller]
    fn refused(document: &Document, old: &str, new: &str, reason: &str) {
        let refused = document.rename(old, new).expect_err(new);
        assert!(refused.message.contains(reason), "{}", refused.message);
    }

    #[test]
    fn a_rename_that_captures_a_reference_or_trades_an_error_is_refused() {
        // `n` names no state, and would name the renamed one.
        let document = chart(
            "<state id=\"s\" initial=\"n\"><transition event=\"e\" target=\"a\"/><state id=\"b\"/></state><final id=\"a\"/>",
        );
        refused(&document, "a", "n", "already refers to 'n'");
        assert!(document.rename("a", "m").is_ok());
        // One error of the reader goes and one of another kind comes.
        let edited = |from: &str| chart(from).found;
        let before = edited("<final id=\"a\" x=\"1\"/>");
        let after = edited("<state id=\"a\"><transition event=\"e\" target=\"gone\"/></state>");
        assert_eq!(before.errors.len(), after.errors.len());
        let new = new_error(&before.errors, &after.errors).expect("a new error");
        assert_eq!(code::of_error(&new.item), "unknown-target");
        assert!(new_error(&after.errors, &after.errors).is_none());
    }

    #[test]
    fn an_empty_id_is_given_a_name_and_stays_an_attribute() {
        for empty in ["id=\"\"", "id = ''", "id=\"  \""] {
            let document = chart(&format!("<state {empty}/>"));
            let [mention] = &document.mentions()[..] else {
                panic!("{:?}", document.mentions())
            };
            let rename = document.rename(&mention.id, "n").expect("an edit");
            let [(range, new)] = &rename.edits[..] else {
                panic!("{rename:?}")
            };
            let text = document.text.as_str();
            let after = format!("{}{new}{}", &text[..range.start], &text[range.end..]);
            assert_eq!(
                chart_errors(&after),
                chart_errors(&text.replace(empty, "id=\"n\""))
            );
            assert!(after.contains("<state id=\"n\"/>"), "{after}");
        }
        // An id that only looks like an attribute is one.
        let document = chart("<state id='id=\"\"'/>");
        assert_eq!(document.mentions()[0].around, ("", ""));
    }

    fn chart_errors(text: &str) -> Vec<&'static str> {
        let found = Document::new(text.to_string()).findings();
        found.into_iter().map(|finding| finding.code).collect()
    }

    #[test]
    fn a_predicate_is_found_however_it_is_spaced_and_escaped() {
        let text = "In ('a')\nIn\t( &#x27;a&#039; )\nIn(&#x22;&#97;&quot;)\nIn&#32;(`a`)\nIn\n('a')\nIn['a'] In ('a.b') _In('a')";
        let document = Document::new(text.to_string());
        assert_eq!(document.unread("a"), [1, 2, 3, 4, 5]);
    }

    #[test]
    fn a_rename_that_changes_who_takes_a_completion_is_refused() {
        let reviewed = "<state id=\"review.legal\"><final id=\"over\"/></state>";
        let taken = |event: &str| {
            chart(&format!(
                "{reviewed}<state id=\"next\"><transition event=\"{event}\" target=\"next\"/></state>"
            ))
        };
        // The descriptor takes the completion of every state below its name.
        refused(
            &taken("x done.state.review"),
            "review.legal",
            "legal",
            "line 1",
        );
        assert!(
            taken("done.state.review")
                .rename("review.legal", "review.law")
                .is_ok()
        );
        assert!(
            taken("done.state *")
                .rename("review.legal", "legal")
                .is_ok()
        );
        // A name that a descriptor for other states takes.
        refused(
            &taken("done.state.other.*"),
            "review.legal",
            "other.legal",
            "line 1",
        );
        // A descriptor that is rewritten takes the completion of others too.
        let both = |own: &str, event: &str| {
            chart(&format!(
                "<state id=\"{own}\"><final id=\"f\"/></state>{reviewed}<state id=\"next\"><transition event=\"{event}\" target=\"next\"/></state>"
            ))
        };
        refused(
            &both("review", "done.state.review"),
            "review",
            "x",
            "line 1",
        );
        refused(&both("x", "done.state.x"), "x", "review", "line 1");
        assert!(both("x", "done.state.x").rename("x", "y").is_ok());
        // An atomic state raises no completion.
        let atomic = chart(
            "<state id=\"a.b\"/><state id=\"next\"><transition event=\"done.state.a\" target=\"next\"/></state>",
        );
        assert!(atomic.rename("a.b", "c").is_ok());
    }

    #[test]
    fn a_completion_named_outside_a_transition_is_told() {
        let document = chart(
            "\n<state id=\"work\"><final id=\"f\"/><transition event=\"done.state.work\" target=\"other\"/></state>\n\
<state id=\"other\"><onentry><raise event=\"done.state.work\"/>\n<raise event=\"done.state.work2\"/>\n<send event=\"done&#46;state.work.x\"/></onentry></state>",
        );
        assert_eq!(document.rename("work", "labour").unwrap().unread, [3, 5]);
        assert!(document.rename("work", "work").unwrap().unread.is_empty());
    }

    #[test]
    fn the_counts_say_when_not_every_error_was_listed() {
        let states: String = (0..2_000)
            .map(|n| {
                format!("<state id=\"s{n}\"><transition event=\"e\" target=\"nope{n}\"/></state>")
            })
            .collect();
        let document = chart(&states);
        let entries = document.states();
        let tallies = document.tallies(&entries);
        assert_eq!(tallies[1].text().as_deref(), Some("at least 1 error"));
        // It has two errors, which are past the bound.
        assert_eq!(tallies[1_500].text().as_deref(), Some("errors not counted"));
        // 2,000 unknown targets and 1,999 unreachable states.
        let findings = document.findings();
        assert_eq!(findings.len(), MAX_DIAGNOSTICS + 1);
        assert_eq!(
            findings[MAX_DIAGNOSTICS].message,
            "2999 more diagnostics are not listed"
        );
    }
}
