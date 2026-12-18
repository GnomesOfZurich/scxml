//! The renderer of the generator's fixed texts: the engine, the action types and the
//! chart-side texts that reach into the engine.
//!
//! Each text is written once, as a template that holds it as it reads in embedded mode,
//! with a slot wherever the shared mode reads otherwise, and a section around the lines
//! written only with the snapshot form. A mark is two or three bytes that start with `$`,
//! which no rendering holds:
//!
//! * `$[` opens a slot: the text up to `$|` is its embedded rendering, the text from there
//!   up to `$]` its shared rendering. A slot has exactly these two renderings.
//! * `$+[` opens a section: the text up to `$|` is written with the snapshot form, the
//!   text from there up to `$]`, if the section has a `$|`, without it.
//!
//! A section may hold slots and a slot may hold a section, but a slot holds no slot and
//! a section no section. The renderer reads a template once, left to right, and writes
//! the chosen rendering of each slot and section, so that its work is linear in the
//! template's length; it needs no other crate.

/// The mode a template is rendered in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    /// The engine written into the module it runs: the text every embedded module holds.
    Embedded,
    /// The engine shared by the chart modules of one crate, generic over their tables.
    Shared,
}

/// What a rendering is asked for: the mode and whether the module has the snapshot form.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Render {
    /// The mode.
    pub(super) mode: Mode,
    /// Whether the lines of the snapshot form are written.
    pub(super) serde: bool,
}

/// A piece of a template, as the scanner reads it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Piece<'t> {
    /// Text up to the next mark.
    Text(&'t str),
    /// `$[`, the start of a slot.
    Slot,
    /// `$+[`, the start of a section.
    Section,
    /// `$|`, the start of a slot's shared rendering or of a section's text without the
    /// snapshot form.
    Else,
    /// `$]`, the end of a slot or a section.
    End,
    /// A `$` that starts no mark, which the renderer writes as text.
    Stray,
}

/// The pieces of a template, read once, left to right.
struct Scanner<'t> {
    rest: &'t str,
}

impl<'t> Scanner<'t> {
    fn new(template: &'t str) -> Self {
        Scanner { rest: template }
    }

    /// Advance past the first `n` bytes of the rest, noting them as read.
    fn take(&mut self, n: usize) -> &'t str {
        let (head, tail) = self.rest.split_at(n);
        self.rest = tail;
        note_read(n);
        head
    }
}

impl<'t> Iterator for Scanner<'t> {
    type Item = Piece<'t>;

    fn next(&mut self) -> Option<Piece<'t>> {
        if self.rest.is_empty() {
            return None;
        }
        match self.rest.find('$') {
            Some(0) => {}
            Some(n) => return Some(Piece::Text(self.take(n))),
            None => return Some(Piece::Text(self.take(self.rest.len()))),
        }
        let piece = if self.rest.starts_with("$+[") {
            self.take(3);
            Piece::Section
        } else if self.rest.starts_with("$[") {
            self.take(2);
            Piece::Slot
        } else if self.rest.starts_with("$|") {
            self.take(2);
            Piece::Else
        } else if self.rest.starts_with("$]") {
            self.take(2);
            Piece::End
        } else {
            self.take(1);
            Piece::Stray
        };
        Some(piece)
    }
}

/// An open slot or section: whether it is a section, and whether the text it reads now
/// is written.
#[derive(Debug, Clone, Copy)]
struct Open {
    section: bool,
    on: bool,
}

/// Render `template` as `how` asks: each slot as its embedded or shared rendering, each
/// section's text with or without the snapshot form. A template that `check` accepts
/// renders every byte outside the marks exactly once or not at all.
pub(super) fn render(template: &str, how: Render) -> String {
    let mut out = String::with_capacity(template.len());
    let mut open: Vec<Open> = Vec::with_capacity(2);
    for piece in Scanner::new(template) {
        match piece {
            Piece::Text(text) => {
                if open.iter().all(|o| o.on) {
                    out.push_str(text);
                }
            }
            Piece::Slot => open.push(Open {
                section: false,
                on: how.mode == Mode::Embedded,
            }),
            Piece::Section => open.push(Open {
                section: true,
                on: how.serde,
            }),
            Piece::Else => {
                if let Some(o) = open.last_mut() {
                    o.on = if o.section {
                        !how.serde
                    } else {
                        how.mode == Mode::Shared
                    };
                }
            }
            Piece::End => {
                open.pop();
            }
            // `check` refuses a stray `$`, so no template the generator holds has one.
            Piece::Stray => {
                if open.iter().all(|o| o.on) {
                    out.push('$');
                }
            }
        }
    }
    out
}

/// What makes a template one the renderer does not read: a mark it does not know, a slot
/// or section left open, closed twice, given two `$|`, or opened inside one of its kind.
#[cfg(test)]
pub(super) fn check(template: &str) -> Result<usize, String> {
    let mut open: Vec<(bool, bool)> = Vec::new();
    let mut opened = 0;
    for piece in Scanner::new(template) {
        match piece {
            Piece::Text(_) => {}
            Piece::Slot | Piece::Section => {
                let section = piece == Piece::Section;
                if open.iter().any(|&(s, _)| s == section) {
                    return Err(format!("a nested {} at piece {opened}", kind(section)));
                }
                open.push((section, false));
                opened += 1;
            }
            Piece::Else => match open.last_mut() {
                Some((_, seen)) if !*seen => *seen = true,
                Some((section, _)) => return Err(format!("a second `$|` in a {}", kind(*section))),
                None => return Err("a `$|` outside a slot or section".to_string()),
            },
            Piece::End => match open.pop() {
                Some((false, false)) => return Err("a slot with one rendering".to_string()),
                Some(_) => {}
                None => return Err("a `$]` that closes nothing".to_string()),
            },
            Piece::Stray => return Err(format!("a `$` that starts no mark after piece {opened}")),
        }
    }
    match open.last() {
        Some(&(section, _)) => Err(format!("a {} left open", kind(section))),
        None => Ok(opened),
    }
}

#[cfg(test)]
fn kind(section: bool) -> &'static str {
    if section { "section" } else { "slot" }
}

#[cfg(test)]
thread_local! {
    /// The bytes of templates the scanner read on this thread.
    static READ: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_read(n: usize) {
    READ.with(|r| r.set(r.get() + n));
}

#[cfg(not(test))]
#[inline(always)]
fn note_read(_: usize) {}

#[cfg(test)]
mod tests {
    use super::{Mode, READ, Render, check, render};
    use crate::codegen::{actions, emit, engine};

    /// Every template the generator holds, by name.
    fn templates() -> Vec<(&'static str, &'static str)> {
        let mut all = vec![
            ("TYPES", actions::TYPES),
            ("ENGINE", engine::ENGINE),
            ("GUARD_FN", engine::GUARD_FN),
            ("ENGINE_REST", engine::ENGINE_REST),
        ];
        all.extend(emit::TEMPLATES.iter().copied());
        all
    }

    /// Every rendering: each mode, with and without the snapshot form.
    const EVERY: [Render; 4] = [
        Render {
            mode: Mode::Embedded,
            serde: false,
        },
        Render {
            mode: Mode::Shared,
            serde: false,
        },
        Render {
            mode: Mode::Embedded,
            serde: true,
        },
        Render {
            mode: Mode::Shared,
            serde: true,
        },
    ];

    #[test]
    fn every_slot_of_the_engine_template_is_known_and_closed() {
        let mut counts = Vec::new();
        for (name, template) in templates() {
            let opened = check(template).unwrap_or_else(|e| panic!("{name}: {e}"));
            counts.push((name, opened));
        }
        // The engine and the action types differ between the modes; `guard_fn` is written
        // as it is in both, by the embedded engine and by a shared chart module.
        for &(name, n) in &counts {
            assert_eq!(n == 0, name == "GUARD_FN", "{counts:?}");
        }
        let refused = [
            "$[a",
            "$[a$]",
            "$[a$|b$|c$]",
            "$]",
            "$|",
            "$[a$[b$|c$]$|d$]",
            "$+[a$+[b$]$]",
            "$x",
            "a$",
        ];
        for bad in refused {
            assert!(check(bad).is_err(), "{bad:?} was read");
        }
        for good in [
            "",
            "a",
            "$[a$|b$]",
            "$+[a$]",
            "$+[a$|b$]",
            "$[a$+[b$|c$]$|d$]",
            "$+[$[a$|b$]$]",
        ] {
            assert!(check(good).is_ok(), "{good:?} was refused");
        }
    }

    #[test]
    fn neither_rendering_leaves_a_slot_mark() {
        for (name, template) in templates() {
            for how in EVERY {
                let text = render(template, how);
                assert!(!text.contains('$'), "{name} {how:?} holds a `$`");
            }
        }
    }

    #[test]
    fn the_embedded_rendering_names_no_shared_item() {
        for (name, template) in templates() {
            for serde in [false, true] {
                let text = render(
                    template,
                    Render {
                        mode: Mode::Embedded,
                        serde,
                    },
                );
                for item in ["Tables", "PhantomData", "<C>", "C::", "engine::", "<Chart>"] {
                    assert!(
                        !text.contains(item),
                        "{name}: the embedded rendering holds {item}"
                    );
                }
            }
        }
    }

    #[test]
    fn rendering_reads_the_template_once() {
        for (name, template) in templates() {
            for how in EVERY {
                READ.with(|r| r.set(0));
                render(template, how);
                let read = READ.with(std::cell::Cell::get);
                assert_eq!(read, template.len(), "{name} {how:?}");
            }
        }
    }

    #[test]
    fn a_slot_writes_one_rendering_and_a_section_one_branch() {
        let t = "a$[b$|c$]d$+[e$|f$]g$+[h$[i$|j$]$]";
        let at = |mode, serde| render(t, Render { mode, serde });
        assert_eq!(at(Mode::Embedded, false), "abdfg");
        assert_eq!(at(Mode::Shared, false), "acdfg");
        assert_eq!(at(Mode::Embedded, true), "abdeghi");
        assert_eq!(at(Mode::Shared, true), "acdeghj");
    }
}
