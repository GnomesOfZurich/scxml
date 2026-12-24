//! Typed durations for `delay`: ISO 8601, and the CSS2 time of a `<send>`.

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::model::is_xml_space;

/// An ISO 8601 duration split into its components, as written.
///
/// Components are kept as written and never converted: a month is not a fixed
/// number of seconds, so turning this into a clock interval is the caller's
/// decision ([`fixed`](Self::fixed) does it for the components that have a
/// fixed length). `PT30M` and `PT0H30M` parse to equal values.
///
/// The components are read through the methods named as them. A duration is
/// built by [`parse`](Self::parse) or
/// [`parse_css_time`](Self::parse_css_time), or from its [`IsoDurationParts`] by
/// `IsoDuration::try_from` ([`TryFrom`]), which refuses a
/// [`nanos`](Self::nanos) of 1,000,000,000 or more, so that no value holds
/// one. serde reads a duration through `try_from`, and so does rkyv's
/// deserialiser with the `rkyv` feature.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize)]
#[cfg_attr(feature = "rkyv", derive(rkyv::Archive, rkyv::Serialize))]
pub struct IsoDuration {
    years: u32,
    months: u32,
    weeks: u32,
    days: u32,
    hours: u32,
    minutes: u32,
    seconds: u32,
    nanos: u32,
}

/// The components of an [`IsoDuration`], each a field of its own, from
/// which `IsoDuration::try_from` builds one:
/// `IsoDurationParts { minutes: 30, ..IsoDurationParts::default() }`.
///
/// It is the constructor's argument only: serde reads an [`IsoDuration`]
/// itself, through the constructor, and reads no `IsoDurationParts`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct IsoDurationParts {
    /// Years (`nY`).
    pub years: u32,
    /// Months (`nM` before the `T`).
    pub months: u32,
    /// Weeks (`nW`).
    pub weeks: u32,
    /// Days (`nD`).
    pub days: u32,
    /// Hours (`nH`).
    pub hours: u32,
    /// Minutes (`nM` after the `T`).
    pub minutes: u32,
    /// Whole seconds (`nS`).
    pub seconds: u32,
    /// The fraction of the seconds component, in nanoseconds: 0 to
    /// 999,999,999. `IsoDuration::try_from` refuses a greater value.
    pub nanos: u32,
}

/// Nanoseconds in a second.
const NANOS_PER_SECOND: u32 = 1_000_000_000;

/// The most digits a fraction of a second holds: nine, a nanosecond.
const FRACTION_DIGITS: u32 = 9;

impl TryFrom<IsoDurationParts> for IsoDuration {
    type Error = ParseDurationError;

    /// The duration of `parts`, refused when its `nanos` is 1,000,000,000
    /// or more.
    fn try_from(parts: IsoDurationParts) -> Result<Self, Self::Error> {
        let IsoDurationParts {
            years,
            months,
            weeks,
            days,
            hours,
            minutes,
            seconds,
            nanos,
        } = parts;
        if nanos >= NANOS_PER_SECOND {
            return refused("the nanoseconds are 1,000,000,000 or more");
        }
        Ok(Self {
            years,
            months,
            weeks,
            days,
            hours,
            minutes,
            seconds,
            nanos,
        })
    }
}

impl<'de> Deserialize<'de> for IsoDuration {
    /// The duration of the components read, through `IsoDuration::try_from`,
    /// so that a `nanos` of 1,000,000,000 or more is refused.
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let Components {
            years,
            months,
            weeks,
            days,
            hours,
            minutes,
            seconds,
            nanos,
        } = Components::deserialize(deserializer)?;
        Self::try_from(IsoDurationParts {
            years,
            months,
            weeks,
            days,
            hours,
            minutes,
            seconds,
            nanos,
        })
        .map_err(serde::de::Error::custom)
    }
}

/// The members serde reads for an [`IsoDuration`], the eight components and
/// no other. The type is private, so the parts struct has no serde form of
/// its own.
#[derive(Deserialize)]
#[serde(
    deny_unknown_fields,
    rename = "IsoDuration",
    expecting = "struct IsoDuration"
)]
struct Components {
    years: u32,
    months: u32,
    weeks: u32,
    days: u32,
    hours: u32,
    minutes: u32,
    seconds: u32,
    nanos: u32,
}

/// The archived components, read back through `IsoDuration::try_from`, so
/// that an archive whose `nanos` is 1,000,000,000 or more is refused.
#[cfg(feature = "rkyv")]
impl<D> rkyv::Deserialize<IsoDuration, D> for ArchivedIsoDuration
where
    D: rkyv::rancor::Fallible + ?Sized,
    D::Error: rkyv::rancor::Source,
{
    fn deserialize(&self, _: &mut D) -> Result<IsoDuration, D::Error> {
        IsoDuration::try_from(IsoDurationParts {
            years: self.years.to_native(),
            months: self.months.to_native(),
            weeks: self.weeks.to_native(),
            days: self.days.to_native(),
            hours: self.hours.to_native(),
            minutes: self.minutes.to_native(),
            seconds: self.seconds.to_native(),
            nanos: self.nanos.to_native(),
        })
        .map_err(<D::Error as rkyv::rancor::Source>::new)
    }
}

impl fmt::Display for IsoDuration {
    /// The canonical text: `P`, then each component that is not zero with
    /// its designator, the time components after `T`; the seconds with their
    /// fraction, written without trailing zeros; `PT0S` for zero.
    /// [`parse`](IsoDuration::parse) of the text returns the value itself.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("P")?;
        for (value, designator) in [
            (self.years, 'Y'),
            (self.months, 'M'),
            (self.weeks, 'W'),
            (self.days, 'D'),
        ] {
            if value > 0 {
                write!(f, "{value}{designator}")?;
            }
        }
        let date_empty = self.years == 0 && self.months == 0 && self.weeks == 0 && self.days == 0;
        if self.hours == 0 && self.minutes == 0 && self.seconds == 0 && self.nanos == 0 {
            return if date_empty {
                f.write_str("T0S")
            } else {
                Ok(())
            };
        }
        f.write_str("T")?;
        for (value, designator) in [(self.hours, 'H'), (self.minutes, 'M')] {
            if value > 0 {
                write!(f, "{value}{designator}")?;
            }
        }
        if self.seconds > 0 || self.nanos > 0 {
            write!(f, "{}", self.seconds)?;
            if self.nanos > 0 {
                let digits = format!("{:09}", self.nanos);
                write!(f, ".{}", digits.trim_end_matches('0'))?;
            }
            f.write_str("S")?;
        }
        Ok(())
    }
}

/// A text that [`IsoDuration::parse`] or [`IsoDuration::parse_css_time`]
/// does not read, or components that `IsoDuration::try_from` refuses, with
/// what is wrong with it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParseDurationError {
    /// What is wrong with the text.
    reason: &'static str,
    /// The form the text was read as.
    form: &'static str,
}

/// The form [`IsoDuration::parse`] reads.
const ISO_FORM: &str = "PnYnMnWnDTnHnMnS, with a fraction on the seconds only";

/// The form [`IsoDuration::parse_css_time`] reads.
const CSS_FORM: &str = "ns or nms, such as 1.5s or 250ms";

impl fmt::Display for ParseDurationError {
    /// What is wrong first, so that a message cut to its first characters
    /// (as a JSON reader's is) still says it, then the form of a duration.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (a duration is written {})", self.reason, self.form)
    }
}

impl std::error::Error for ParseDurationError {}

/// A component of an [`IsoDuration`] whose length depends on the calendar,
/// so that [`IsoDuration::fixed`] cannot convert it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Unresolvable {
    /// The duration holds years.
    Years,
    /// The duration holds months.
    Months,
}

impl fmt::Display for Unresolvable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Years => "a duration with years has no fixed length",
            Self::Months => "a duration with months has no fixed length",
        })
    }
}

impl std::error::Error for Unresolvable {}

/// The refusal of `parse` for `reason`.
fn refused<T>(reason: &'static str) -> Result<T, ParseDurationError> {
    Err(ParseDurationError {
        reason,
        form: ISO_FORM,
    })
}

impl IsoDuration {
    /// Parse `PnYnMnWnDTnHnMnS`: whole-number components in that order, the
    /// seconds with an optional fraction of one to nine digits after a full
    /// stop (`PT1.5S`, `PT0.250S`), which is [`nanos`](Self::nanos). The
    /// components it reads go through `IsoDuration::try_from`.
    ///
    /// The four characters XML counts as white space (space, tab, line feed
    /// and carriage return) around the text are removed; any other white
    /// space, such as U+00A0, is part of the text and refused.
    ///
    /// Refuses anything else: a missing `P`, no component at all, a `T` with
    /// nothing after it, a repeated or out-of-order designator, a number
    /// with no designator, a fraction on a component other than the seconds,
    /// a fraction with no digit or more than nine, a comma as the decimal
    /// sign, or a value that overflows `u32`.
    ///
    /// ```rust
    /// use scxml::IsoDuration;
    ///
    /// let delay = IsoDuration::parse(" PT1M30.25S ").unwrap();
    /// assert_eq!((delay.minutes(), delay.seconds(), delay.nanos()), (1, 30, 250_000_000));
    /// assert_eq!(delay.fixed(), Ok(std::time::Duration::from_millis(90_250)));
    /// // A month has no fixed length.
    /// assert!(IsoDuration::parse("P1M").unwrap().fixed().is_err());
    /// assert!(IsoDuration::parse("PT1,5S").is_err());
    /// ```
    pub fn parse(text: &str) -> Result<Self, ParseDurationError> {
        let Some(body) = text.trim_matches(is_xml_space).strip_prefix('P') else {
            return refused("it does not start with P");
        };
        let mut out = IsoDurationParts::default();
        let mut in_time = false;
        let mut components = 0usize;
        let mut time_components = 0usize;
        let mut last_rank: i8 = -1;
        let mut digits: Option<u32> = None;
        // The fraction after a full stop: its value and its count of digits.
        let mut fraction: Option<(u32, u32)> = None;
        for c in body.chars() {
            match c {
                '0'..='9' => {
                    let d = u32::from(c) - u32::from('0');
                    if let Some((value, count)) = &mut fraction {
                        if *count == FRACTION_DIGITS {
                            return refused("a fraction has more than nine digits");
                        }
                        // At most nine digits, so the value stays below 10^9.
                        *value = *value * 10 + d;
                        *count += 1;
                        continue;
                    }
                    let next = digits
                        .unwrap_or(0)
                        .checked_mul(10)
                        .and_then(|n| n.checked_add(d));
                    let Some(next) = next else {
                        return refused("a number does not fit in 32 bits");
                    };
                    digits = Some(next);
                }
                'T' => {
                    if in_time || digits.is_some() {
                        return refused("a T is repeated or follows a number");
                    }
                    in_time = true;
                }
                '.' => {
                    if digits.is_none() {
                        return refused("a fraction has no whole number before it");
                    }
                    if fraction.is_some() {
                        return refused("a number holds two full stops");
                    }
                    fraction = Some((0, 0));
                }
                ',' => return refused("a fraction is written with a comma, not a full stop"),
                _ => {
                    let Some(n) = digits.take() else {
                        return refused("a designator has no number before it");
                    };
                    if let Some((value, count)) = fraction.take() {
                        if count == 0 {
                            return refused("a fraction has no digit");
                        }
                        if !in_time || c != 'S' {
                            return refused("a component other than the seconds holds a fraction");
                        }
                        out.nanos = value * 10u32.pow(FRACTION_DIGITS - count);
                    }
                    let (rank, slot) = match (in_time, c) {
                        (false, 'Y') => (0, &mut out.years),
                        (false, 'M') => (1, &mut out.months),
                        (false, 'W') => (2, &mut out.weeks),
                        (false, 'D') => (3, &mut out.days),
                        (true, 'H') => (4, &mut out.hours),
                        (true, 'M') => (5, &mut out.minutes),
                        (true, 'S') => (6, &mut out.seconds),
                        _ => return refused("a character is no designator in its place"),
                    };
                    if rank <= last_rank {
                        return refused("a designator is repeated or out of order");
                    }
                    last_rank = rank;
                    *slot = n;
                    components += 1;
                    if in_time {
                        time_components += 1;
                    }
                }
            }
        }
        if digits.is_some() {
            return refused("a number has no designator after it");
        }
        if components == 0 {
            return refused("it has no component");
        }
        if in_time && time_components == 0 {
            return refused("a T has no component after it");
        }
        // At most nine digits of a fraction: the constructor accepts every
        // value read here.
        Self::try_from(out)
    }

    /// Parse a CSS2 time, the form section 6.2.2 of the Recommendation gives
    /// the `delay` of a `<send>`: a number with `s` or `ms` directly after
    /// it, in either case (`1s`, `.5s`, `250ms`). The value holds whole
    /// seconds and [`nanos`](Self::nanos) only, so it is always
    /// [`fixed`](Self::fixed), and [`Display`](fmt::Display) writes it in
    /// the ISO 8601 form.
    ///
    /// White space around the text is removed as [`parse`](Self::parse)
    /// removes it. Refuses anything else: another unit or none, a number
    /// with a minus sign, with no digit or with no digit after its full
    /// stop, a fraction finer than a nanosecond (more than nine digits
    /// before `s`, six before `ms`), or more than `u32::MAX` seconds.
    ///
    /// ```rust
    /// use scxml::IsoDuration;
    ///
    /// assert_eq!(IsoDuration::parse_css_time("1.5s"), IsoDuration::parse("PT1.5S"));
    /// assert_eq!(IsoDuration::parse_css_time("90000ms"), IsoDuration::parse("PT90S"));
    /// assert!(IsoDuration::parse_css_time("PT1S").is_err());
    /// ```
    pub fn parse_css_time(text: &str) -> Result<Self, ParseDurationError> {
        const NANOS_PER_SECOND: u128 = 1_000_000_000;
        let refused = |reason| {
            Err(ParseDurationError {
                reason,
                form: CSS_FORM,
            })
        };
        let text = text.trim_matches(is_xml_space);
        let Some(number) = text.strip_suffix(['s', 'S']) else {
            return refused("it does not end with s or ms");
        };
        // The digits a fraction may have: down to a nanosecond.
        let (number, places) = match number.strip_suffix(['m', 'M']) {
            Some(number) => (number, FRACTION_DIGITS - 3),
            None => (number, FRACTION_DIGITS),
        };
        let number = number.strip_prefix('+').unwrap_or(number);
        let (whole, fraction) = match number.split_once('.') {
            Some((_, "")) => return refused("a fraction has no digit"),
            Some(split) => split,
            None if number.is_empty() => return refused("a unit has no number before it"),
            None => (number, ""),
        };
        let mut value: u128 = 0;
        for c in whole.chars().chain(fraction.chars()) {
            let Some(digit) = c.to_digit(10) else {
                return refused("a number holds a character that is no digit");
            };
            value = value.saturating_mul(10).saturating_add(digit.into());
        }
        let missing = u32::try_from(fraction.len())
            .ok()
            .and_then(|written| places.checked_sub(written));
        let Some(missing) = missing else {
            return refused("a fraction is finer than a nanosecond");
        };
        let nanos = value.saturating_mul(10u128.pow(missing));
        let (Ok(seconds), Ok(nanos)) = (
            u32::try_from(nanos / NANOS_PER_SECOND),
            u32::try_from(nanos % NANOS_PER_SECOND),
        ) else {
            return refused("a number does not fit in 32 bits");
        };
        Self::try_from(IsoDurationParts {
            seconds,
            nanos,
            ..IsoDurationParts::default()
        })
    }

    /// Years (`nY`).
    pub const fn years(&self) -> u32 {
        self.years
    }

    /// Months (`nM` before the `T`).
    pub const fn months(&self) -> u32 {
        self.months
    }

    /// Weeks (`nW`).
    pub const fn weeks(&self) -> u32 {
        self.weeks
    }

    /// Days (`nD`).
    pub const fn days(&self) -> u32 {
        self.days
    }

    /// Hours (`nH`).
    pub const fn hours(&self) -> u32 {
        self.hours
    }

    /// Minutes (`nM` after the `T`).
    pub const fn minutes(&self) -> u32 {
        self.minutes
    }

    /// Whole seconds (`nS`).
    pub const fn seconds(&self) -> u32 {
        self.seconds
    }

    /// The fraction of the seconds component, in nanoseconds: 0 to
    /// 999,999,999. [`parse`](Self::parse) reads it from one to nine digits
    /// after a full stop in the seconds (`PT1.5S` is 1 second and 500,000,000
    /// nanoseconds); no other component holds a fraction.
    pub const fn nanos(&self) -> u32 {
        self.nanos
    }

    /// Whether every component is zero.
    pub const fn is_zero(&self) -> bool {
        self.years == 0
            && self.months == 0
            && self.weeks == 0
            && self.days == 0
            && self.hours == 0
            && self.minutes == 0
            && self.seconds == 0
            && self.nanos == 0
    }

    /// The duration as a clock interval, taking a week as 7 days and a day
    /// as 24 hours; refused for a duration that holds years or months, whose
    /// length depends on the calendar.
    ///
    /// The seconds are added in `u64`, in which every component fits, so it
    /// returns for every value.
    pub fn fixed(&self) -> Result<std::time::Duration, Unresolvable> {
        if self.years > 0 {
            return Err(Unresolvable::Years);
        }
        if self.months > 0 {
            return Err(Unresolvable::Months);
        }
        // Every component is a u32: u32::MAX weeks are below 2^52 seconds,
        // so the sum stays far below u64::MAX.
        let days = u64::from(self.weeks) * 7 + u64::from(self.days);
        let seconds = days * 86_400
            + u64::from(self.hours) * 3_600
            + u64::from(self.minutes) * 60
            + u64::from(self.seconds);
        // `nanos` is below a second, so nothing carries into the seconds.
        Ok(std::time::Duration::new(seconds, self.nanos))
    }
}

impl std::str::FromStr for IsoDuration {
    type Err = ParseDurationError;

    /// [`IsoDuration::parse`].
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn a_css2_time_is_a_number_with_s_or_ms() {
        let css = |text: &str| IsoDuration::parse_css_time(text).map(|d| d.to_string());
        for (text, expected) in [
            ("1s", "PT1S"),
            ("0s", "PT0S"),
            ("007s", "PT7S"),
            ("+2S", "PT2S"),
            (".5s", "PT0.5S"),
            ("1.000000001s", "PT1.000000001S"),
            ("250ms", "PT0.25S"),
            ("0.000001Ms", "PT0.000000001S"),
            ("\t90000ms\n", "PT90S"),
            ("4294967295.999999999s", "PT4294967295.999999999S"),
            ("4294967295999mS", "PT4294967295.999S"),
        ] {
            assert_eq!(css(text), Ok(expected.to_string()), "{text:?}");
        }
        let long = format!("{}s", "9".repeat(400));
        for (text, reason) in [
            ("", "it does not end with s or ms"),
            ("1", "it does not end with s or ms"),
            ("PT1S", "a number holds a character that is no digit"),
            ("s", "a unit has no number before it"),
            ("+ms", "a unit has no number before it"),
            ("1.s", "a fraction has no digit"),
            (".ms", "a fraction has no digit"),
            ("-1s", "a number holds a character that is no digit"),
            ("++1s", "a number holds a character that is no digit"),
            ("1 s", "a number holds a character that is no digit"),
            ("1.5.5s", "a number holds a character that is no digit"),
            ("\u{0661}s", "a number holds a character that is no digit"),
            ("1.0000000001s", "a fraction is finer than a nanosecond"),
            ("1.0000001ms", "a fraction is finer than a nanosecond"),
            ("4294967296s", "a number does not fit in 32 bits"),
            ("4294967296000ms", "a number does not fit in 32 bits"),
            (&long, "a number does not fit in 32 bits"),
        ] {
            assert_eq!(
                css(text).map_err(|e| e.to_string()),
                Err(format!(
                    "{reason} (a duration is written ns or nms, such as 1.5s or 250ms)"
                )),
                "{text:?}"
            );
        }
    }

    /// The duration of `parts`, which the test keeps in range.
    fn built(parts: IsoDurationParts) -> IsoDuration {
        IsoDuration::try_from(parts).expect("the components are in range")
    }

    #[test]
    fn delays_parse_by_one_definition() {
        let at = |seconds, nanos| {
            built(IsoDurationParts {
                seconds,
                nanos,
                ..IsoDurationParts::default()
            })
        };
        assert_eq!(
            IsoDuration::parse("PT30M").map(|d| d.minutes()),
            Ok(30),
            "PT30M"
        );
        assert_eq!(IsoDuration::parse("PT0.5S"), Ok(at(0, 500_000_000)));
        assert_eq!(IsoDuration::parse("PT1.500S"), Ok(at(1, 500_000_000)));
        assert_eq!(IsoDuration::parse(" PT5S "), Ok(at(5, 0)));
        assert_eq!(IsoDuration::parse("\t\r\nPT5S\n"), Ok(at(5, 0)));
        assert_eq!(IsoDuration::parse("PT0.123456789S"), Ok(at(0, 123_456_789)));
        assert_eq!(IsoDuration::parse("PT2.000000001S"), Ok(at(2, 1)));
        assert_eq!(
            IsoDuration::parse("P1DT1H0.25S"),
            Ok(built(IsoDurationParts {
                days: 1,
                hours: 1,
                nanos: 250_000_000,
                ..IsoDurationParts::default()
            }))
        );
        for bad in [
            "P1.5D",
            "PT30",
            "P",
            "PT",
            "P1D1Y",
            "P1DT",
            "PT1.S",
            "PT0.1234567891S",
            "PT.5S",
            "PT1.5",
            "PT1.5.5S",
            "PT1.5M",
            "PT1,5S",
            "P1.5DT1S",
            "\u{a0}PT5S",
            "PT5S\u{a0}",
            "\u{2003}PT5S",
        ] {
            assert!(IsoDuration::parse(bad).is_err(), "{bad:?}");
        }
    }

    /// A component: zero, small, or anything a `u32` holds.
    fn component() -> impl Strategy<Value = u32> {
        prop_oneof![Just(0u32), 1..100u32, any::<u32>()]
    }

    /// A fraction of a second below one second: none, whole milliseconds, or
    /// any count of nanoseconds.
    fn fraction() -> impl Strategy<Value = u32> {
        prop_oneof![
            Just(0u32),
            (1..1_000u32).prop_map(|ms| ms * 1_000_000),
            0..NANOS_PER_SECOND,
        ]
    }

    proptest! {
        #[test]
        fn display_then_parse_is_the_identity(
            years in component(),
            months in component(),
            weeks in component(),
            days in component(),
            hours in component(),
            minutes in component(),
            seconds in component(),
            nanos in fraction(),
        ) {
            let d = built(IsoDurationParts {
                years, months, weeks, days, hours, minutes, seconds, nanos,
            });
            let text = d.to_string();
            prop_assert_eq!(IsoDuration::parse(&text), Ok(d), "{}", text);
        }
    }

    #[test]
    fn the_constructor_keeps_nanos_below_a_second() {
        let parts = |nanos| IsoDurationParts {
            seconds: u32::MAX,
            nanos,
            ..IsoDurationParts::default()
        };
        let most = built(parts(NANOS_PER_SECOND - 1));
        assert_eq!(most.to_string(), "PT4294967295.999999999S");
        assert_eq!(IsoDuration::parse(&most.to_string()), Ok(most));
        for nanos in [NANOS_PER_SECOND, NANOS_PER_SECOND + 1, u32::MAX] {
            let refused = IsoDuration::try_from(parts(nanos)).expect_err("refused");
            assert!(refused.to_string().contains("1,000,000,000"), "{refused}");
        }
    }

    #[cfg(feature = "rkyv")]
    #[test]
    fn an_archive_whose_nanos_is_a_second_or_more_is_refused() {
        let archive = |d: &IsoDuration| {
            rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(
                d,
                rkyv::util::AlignedVec::<16>::new(),
            )
            .expect("archives")
        };
        // Bytes that no constructor writes: the value is put together from
        // its fields here only to archive it.
        let hostile = IsoDuration {
            nanos: NANOS_PER_SECOND,
            ..IsoDuration::default()
        };
        let read = rkyv::from_bytes::<IsoDuration, rkyv::rancor::Error>(&archive(&hostile));
        assert!(read.is_err(), "{read:?}");
        let inside = IsoDuration::parse("PT1.999999999S").expect("parses");
        let read = rkyv::from_bytes::<IsoDuration, rkyv::rancor::Error>(&archive(&inside));
        assert_eq!(read.ok(), Some(inside));
    }

    #[test]
    fn parses_the_forms_the_examples_use() {
        let m = IsoDuration::parse("PT30M").expect("PT30M parses");
        assert_eq!((m.minutes(), m.hours(), m.days()), (30, 0, 0));
        assert_eq!(IsoDuration::parse("P14D").expect("P14D parses").days(), 14);
        assert_eq!(
            IsoDuration::parse("PT48H").expect("PT48H parses").hours(),
            48
        );
        let all = IsoDuration::parse("P1Y2M3W4DT5H6M7S").expect("full form parses");
        assert_eq!(
            (
                all.years(),
                all.months(),
                all.weeks(),
                all.days(),
                all.hours(),
                all.minutes(),
                all.seconds()
            ),
            (1, 2, 3, 4, 5, 6, 7)
        );
    }

    #[test]
    fn display_writes_the_canonical_text() {
        let d = |f: fn(&mut IsoDurationParts)| {
            let mut parts = IsoDurationParts::default();
            f(&mut parts);
            built(parts).to_string()
        };
        assert_eq!(IsoDuration::default().to_string(), "PT0S");
        assert_eq!(
            IsoDuration::parse("P1Y2M3W4DT5H6M7S")
                .expect("full form parses")
                .to_string(),
            "P1Y2M3W4DT5H6M7S"
        );
        assert_eq!(d(|d| d.days = 2), "P2D");
        assert_eq!(d(|d| d.minutes = 30), "PT30M");
        assert_eq!(
            d(|d| {
                d.weeks = 1;
                d.hours = 2;
            }),
            "P1WT2H"
        );
        assert_eq!(
            d(|d| {
                d.seconds = 1;
                d.nanos = 500_000_000;
            }),
            "PT1.5S"
        );
        assert_eq!(d(|d| d.nanos = 1_000), "PT0.000001S");
        assert_eq!(d(|d| d.nanos = 123_456_789), "PT0.123456789S");
        assert_eq!(
            IsoDuration::parse(" PT0H30M ").map(|d| d.to_string()),
            Ok("PT30M".into())
        );
    }

    #[test]
    fn fixed_converts_weeks_and_refuses_months() {
        let d = built(IsoDurationParts {
            weeks: 1,
            days: 1,
            hours: 1,
            minutes: 1,
            seconds: 1,
            nanos: 5,
            ..IsoDurationParts::default()
        });
        assert_eq!(
            d.fixed(),
            Ok(std::time::Duration::new(8 * 86_400 + 3_661, 5))
        );
        assert!(!d.is_zero());
        assert!(IsoDuration::default().is_zero());
        assert_eq!(
            IsoDuration::default().fixed(),
            Ok(std::time::Duration::ZERO)
        );

        let months = IsoDurationParts {
            months: 1,
            ..IsoDurationParts::default()
        };
        assert_eq!(built(months).fixed(), Err(Unresolvable::Months));
        let years = IsoDurationParts { years: 1, ..months };
        assert_eq!(built(years).fixed(), Err(Unresolvable::Years));
        assert!(Unresolvable::Months.to_string().contains("month"));
        assert!(Unresolvable::Years.to_string().contains("year"));

        let fixed = |text: &str| IsoDuration::parse(text).map(|d| d.fixed());
        assert_eq!(
            fixed("P1W"),
            Ok(Ok(std::time::Duration::from_secs(604_800)))
        );
        assert_eq!(
            fixed("PT1.5S"),
            Ok(Ok(std::time::Duration::from_millis(1_500)))
        );
        assert_eq!(fixed("P1M"), Ok(Err(Unresolvable::Months)));
        assert_eq!(fixed("P1Y"), Ok(Err(Unresolvable::Years)));
        let most = built(IsoDurationParts {
            years: 0,
            months: 0,
            weeks: u32::MAX,
            days: u32::MAX,
            hours: u32::MAX,
            minutes: u32::MAX,
            seconds: u32::MAX,
            nanos: NANOS_PER_SECOND - 1,
        });
        let max = u64::from(u32::MAX);
        let seconds = max * 7 * 86_400 + max * 86_400 + max * 3_600 + max * 60 + max;
        assert_eq!(
            most.fixed(),
            Ok(std::time::Duration::new(seconds, 999_999_999))
        );
    }

    #[test]
    fn equal_durations_written_differently_are_equal() {
        assert_eq!(IsoDuration::parse("PT30M"), IsoDuration::parse(" PT0H30M "));
        assert_eq!("PT30M".parse::<IsoDuration>(), IsoDuration::parse("PT30M"));
        assert!(IsoDuration::parse("PT1.5S").is_ok());
        assert_eq!(
            IsoDuration::parse("PT1.5S"),
            IsoDuration::parse("PT1.500000000S")
        );
        let err = IsoDuration::parse("P1.5D").expect_err("a fraction of days is refused");
        assert!(err.to_string().contains("PnYnMnWnDTnHnMnS"), "{err}");
    }

    #[test]
    fn rejects_malformed_input() {
        for bad in [
            "",
            "P",
            "PT",
            "30M",
            "PT30",
            "P1H",
            "PT1D",
            "P1D1Y",
            "PT1M1H",
            "P1.5D",
            "P1D1D",
            "PTT1S",
            "P99999999999D",
        ] {
            assert!(IsoDuration::parse(bad).is_err(), "{bad:?}");
        }
    }
}
