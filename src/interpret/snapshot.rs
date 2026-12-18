//! A configuration in the form a caller stores: ids, never positions, with
//! the fingerprint of the chart it belongs to.

use std::borrow::Borrow;
use std::collections::BTreeMap;

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use super::check::{at, checked, checked_ids};
use super::{Configuration, HeldConfiguration, Machine, StepError};
use crate::resolve::{FINGERPRINT_VERSION, Fingerprint, ResolvedChart};

/// A configuration to store, and to read back into the machine of the same
/// chart only: [`Machine::snapshot`] writes it, [`Machine::restore`] reads
/// it.
///
/// It holds state ids, never positions, so it stays readable whatever the
/// order of the chart's tables, and the chart's
/// [`fingerprint`](ResolvedChart::fingerprint) with the version of its
/// procedure, so it is never read into another chart. serde reads it with
/// unknown fields refused; with the `rkyv` feature it archives too.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Snapshot {
    /// The fingerprint of the chart the configuration belongs to.
    pub fingerprint: Fingerprint,
    /// The version of the fingerprint's procedure,
    /// [`FINGERPRINT_VERSION`] when it was written.
    pub fingerprint_version: u8,
    /// The active state ids, in document order.
    pub active: Vec<CompactString>,
    /// The recorded history, keyed by history state id; values in document
    /// order.
    pub history: BTreeMap<CompactString, Vec<CompactString>>,
}

impl<C: Borrow<ResolvedChart>> Machine<C> {
    /// The snapshot of `cfg`, after [`check`](Self::check): its active
    /// states and records in document order, without repeats, with the
    /// chart's fingerprint, which the machine computes once, at its first
    /// snapshot or restore.
    pub fn snapshot(&self, cfg: &Configuration) -> Result<Snapshot, StepError> {
        let ir = self.ir();
        let positions = checked(ir, &self.index(), cfg)?;
        let id = |i: &usize| at(ir, *i).map(|s| s.id.clone());
        let mut history = BTreeMap::new();
        for (h, record) in &positions.history {
            history.insert(id(h)?, record.iter().map(id).collect::<Result<_, _>>()?);
        }
        Ok(Snapshot {
            fingerprint: self.fingerprint(),
            fingerprint_version: FINGERPRINT_VERSION,
            active: positions.active.iter().map(id).collect::<Result<_, _>>()?,
            history,
        })
    }

    /// The configuration `snapshot` holds, for this machine's chart. A
    /// snapshot of another chart, or written under another version of the
    /// fingerprint's procedure, is refused as
    /// [`StepError::SnapshotMismatch`]; the configuration it holds is then
    /// refused by [`check`](Self::check) as any other.
    pub fn restore(&self, snapshot: &Snapshot) -> Result<Configuration, StepError> {
        self.same_chart(snapshot)?;
        let cfg = Configuration {
            active: snapshot.active.clone(),
            history: snapshot.history.clone(),
        };
        self.check(&cfg)?;
        Ok(cfg)
    }

    /// The configuration `snapshot` holds, checked once and held by position
    /// for [`step_held`](Self::step_held): [`restore`](Self::restore) and
    /// [`hold`](Self::hold) with one check between them, and with their
    /// refusals.
    pub fn hold_snapshot(&self, snapshot: &Snapshot) -> Result<HeldConfiguration, StepError> {
        self.fully_checked()?;
        self.same_chart(snapshot)?;
        let positions = checked_ids(
            self.ir(),
            &self.index(),
            &snapshot.active,
            &snapshot.history,
        )?;
        Ok(self.held(positions.active, positions.history))
    }

    /// Refuse a snapshot of another chart, or one written under another
    /// version of the fingerprint's procedure.
    fn same_chart(&self, snapshot: &Snapshot) -> Result<(), StepError> {
        let expected = self.fingerprint();
        if snapshot.fingerprint_version != FINGERPRINT_VERSION || snapshot.fingerprint != expected {
            return Err(StepError::SnapshotMismatch {
                expected,
                found: snapshot.fingerprint,
                version: snapshot.fingerprint_version,
            });
        }
        Ok(())
    }
}
