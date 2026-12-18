// The form of an outcome of run.mjs that check.mjs compares with its
// recording under a runtime other than Node, which made the recordings:
// every error text in it with the engine's wording taken out. Under Node the
// whole text is compared. See README.md ("Errors").

// The kinds of error the engine raises itself. Their messages are the
// engine's wording (V8's under Node, JavaScriptCore's under Bun), not
// XState's, so only the kind is compared.
const ENGINE_KINDS = new Set([
  'TypeError',
  'RangeError',
  'ReferenceError',
  'SyntaxError',
  'EvalError',
  'URIError'
]);

// Whether this runtime is Node, under which the recordings were made. Bun
// and Deno name themselves in process.versions.
export function runtimeIsNode() {
  return process.versions.bun === undefined && process.versions.deno === undefined;
}

// The kind of an error the engine raised, read from the head of its text
// ("TypeError: ..."); undefined for any other text.
export function errorKind(text) {
  const colon = text.indexOf(':');
  const kind = colon > 0 ? text.slice(0, colon) : undefined;
  return ENGINE_KINDS.has(kind) ? kind : undefined;
}

const GUARD_HEAD = "Error: Unable to evaluate guard '";
const GUARD_TAIL = "' in transition for event '";

// The text that stands for a message of the engine that XState copied into
// one of its own.
export const ENGINE_CAUSE = '(a message of the engine)';

// The guard named in XState's message for a guard that threw: its own line,
// then the message of what the guard threw. Undefined for another text.
function guardOf(text) {
  if (!text.startsWith(GUARD_HEAD)) {
    return undefined;
  }
  const end = text.indexOf(GUARD_TAIL, GUARD_HEAD.length);
  return end < 0 ? undefined : text.slice(GUARD_HEAD.length, end);
}

// Whether XState called a function of the engine as the guard `name`: with
// plain implementations, a guard left unimplemented whose name is a method
// of Object.prototype reads that method, and what it throws is the engine's.
function engineGuard(name, input) {
  return (
    input?.implementations === 'plain' &&
    (input.missingGuards ?? []).includes(name) &&
    typeof Object.getOwnPropertyDescriptor(Object.prototype, name)?.value === 'function'
  );
}

// An error text with the engine's wording taken out: the kind alone for an
// error the engine raised; XState's own line and ENGINE_CAUSE for XState's
// message about a guard that is a function of the engine; any other text,
// XState's or the runner's, whole.
export function errorWithoutWording(text, input) {
  const kind = errorKind(text);
  if (kind !== undefined) {
    return kind;
  }
  const guard = guardOf(text);
  const newline = text.indexOf('\n');
  if (guard !== undefined && newline >= 0 && engineGuard(guard, input)) {
    return `${text.slice(0, newline + 1)}${ENGINE_CAUSE}`;
  }
  return text;
}

// A copy of `outcome` with every `error` and `thrown` text, at any depth,
// in the form errorWithoutWording gives. `input` is the case's input.
export function withoutEngineWording(outcome, input) {
  if (Array.isArray(outcome)) {
    return outcome.map((item) => withoutEngineWording(item, input));
  }
  if (outcome === null || typeof outcome !== 'object') {
    return outcome;
  }
  // Keys are defined, not assigned, so that a key named __proto__ (a state
  // value can hold one) stays a key of the copy.
  const copy = {};
  for (const [key, value] of Object.entries(outcome)) {
    Object.defineProperty(copy, key, {
      value:
        (key === 'error' || key === 'thrown') && typeof value === 'string'
          ? errorWithoutWording(value, input)
          : withoutEngineWording(value, input),
      enumerable: true,
      writable: true,
      configurable: true
    });
  }
  return copy;
}
