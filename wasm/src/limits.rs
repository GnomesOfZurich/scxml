//! The limits a constructor reads under, from the caller's `limits` object.

use scxml::Depth;
use scxml::sanitize::InputLimits;

use crate::payloads::Failure;

/// The default byte bound of a JSON document as a multiple of
/// `maxInputBytes`, which bounds an XML document: 16 times 1 MB.
///
/// `toJson` writes every field of every state, so the JSON of a chart is
/// several times its XML: an atomic state of about 15 bytes of XML is about
/// 100 bytes of JSON. Under the XML bound a chart that `fromXml` read would
/// be refused by `fromJson` when its JSON is read back. A chart inside the
/// default state, transition and action limits serialises to less than this,
/// so those counts stay the bound that matters.
pub const JSON_BYTES_FACTOR: usize = 16;

/// The keys of a `limits` object, in the order the declarations list them.
pub const LIMIT_KEYS: [&str; 10] = [
    "maxInputBytes",
    "maxJsonBytes",
    "maxStates",
    "maxDepth",
    "maxTransitions",
    "maxActions",
    "maxTargets",
    "maxTargetsPerTransition",
    "maxHistorySteps",
    "maxAttributeBytes",
];

/// The limits a chart is read under: the library's input limits, and the
/// byte bound of a JSON document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Limits {
    /// The bounds of every reader and of the draft check.
    pub input: InputLimits,
    /// The byte bound of a JSON document (`fromJson`, `fromXstate`).
    pub json_bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        let input = InputLimits::default();
        let json_bytes = input.max_input_bytes().saturating_mul(JSON_BYTES_FACTOR);
        Self { input, json_bytes }
    }
}

impl Limits {
    /// The limits of a `limits` argument given as JSON text: `None` (the
    /// argument was `undefined` or `null`) for the defaults, otherwise an
    /// object whose keys are among [`LIMIT_KEYS`], each a whole number.
    /// `maxJsonBytes` defaults to [`JSON_BYTES_FACTOR`] times `maxInputBytes`.
    /// A number larger than the platform's `usize` counts as the largest.
    ///
    /// # Errors
    ///
    /// [`Failure::invalid`] naming the key, for an argument that is not an
    /// object, an unknown key, a value that is not a whole number, and a
    /// `maxDepth` past `Depth::CEILING`.
    pub fn read(json: Option<&str>) -> Result<Self, Failure> {
        let Some(json) = json else {
            return Ok(Self::default());
        };
        let value: serde_json::Value =
            serde_json::from_str(json).map_err(|e| Failure::invalid(format!("limits: {e}")))?;
        let serde_json::Value::Object(map) = value else {
            if value.is_null() {
                return Ok(Self::default());
            }
            return Err(Failure::invalid("limits must be an object"));
        };
        let mut input = InputLimits::default();
        let mut json_bytes = None;
        for (key, value) in &map {
            if !LIMIT_KEYS.contains(&key.as_str()) {
                return Err(Failure::invalid(format!(
                    "limits: unknown key '{key}'; the keys are {}",
                    LIMIT_KEYS.join(", ")
                )));
            }
            let number = whole(key, value)?;
            input = match key.as_str() {
                "maxInputBytes" => input.with_max_input_bytes(number),
                "maxJsonBytes" => {
                    json_bytes = Some(number);
                    input
                }
                "maxStates" => input.with_max_states(number),
                "maxDepth" => input.with_max_depth(Depth::new(number).ok_or_else(|| {
                    Failure::invalid(format!(
                        "limits.maxDepth is {number}, past the ceiling of {}",
                        Depth::CEILING
                    ))
                })?),
                "maxTransitions" => input.with_max_transitions(number),
                "maxActions" => input.with_max_actions(number),
                "maxTargets" => input.with_max_targets(number),
                "maxTargetsPerTransition" => input.with_max_targets_per_transition(number),
                "maxHistorySteps" => input.with_max_history_steps(number),
                // The last of LIMIT_KEYS, the key checked above.
                _ => input.with_max_attribute_bytes(number),
            };
        }
        let json_bytes =
            json_bytes.unwrap_or_else(|| input.max_input_bytes().saturating_mul(JSON_BYTES_FACTOR));
        Ok(Self { input, json_bytes })
    }

    /// The input limits with the byte bound of a JSON document.
    pub fn for_json(&self) -> InputLimits {
        self.input.clone().with_max_input_bytes(self.json_bytes)
    }
}

/// The whole number `value` holds, the key named in the refusal.
fn whole(key: &str, value: &serde_json::Value) -> Result<usize, Failure> {
    let number = value.as_u64().ok_or_else(|| {
        Failure::invalid(format!("limits.{key} must be a whole number, not {value}"))
    })?;
    Ok(usize::try_from(number).unwrap_or(usize::MAX))
}
