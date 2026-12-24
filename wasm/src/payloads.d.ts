// The arguments and results of the Chart class. Every interface lists each
// key its value holds; a key marked `?` is left out when it holds nothing.

/** Chart JSON as `Chart.toJson` writes it and `Chart.fromJson` reads it. */
export type ChartJsonText = string & { readonly __format: "scxml-chart-json" };

/** The resolved chart's JSON envelope, as `Chart.resolve` writes it. */
export type IrJsonText = string & { readonly __format: "scxml-ir" };

/** The bounds a constructor reads under; every key is optional. */
export interface Limits {
  maxInputBytes?: number;
  maxJsonBytes?: number;
  maxStates?: number;
  maxDepth?: number;
  maxTransitions?: number;
  maxActions?: number;
  maxTargets?: number;
  maxTargetsPerTransition?: number;
  maxHistorySteps?: number;
  maxAttributeBytes?: number;
}

/** The options of `Chart.toDot`. */
export interface DotOptions {
  fold?: string[];
}

/** A refusal: the name of the error's variant and its text. */
export interface Refusal {
  kind: string;
  message: string;
}

/** What every method throws: an `Error` whose name is `ScxmlError`. */
export interface ScxmlError extends Error {
  name: "ScxmlError";
  kind: string;
}

/** What a reader noticed and did not refuse. */
export interface ChartWarning {
  kind: string;
  message: string;
  state: string | null;
}

/** An attribute in another namespace that the chart keeps. */
export interface ExtensionJson {
  name: string;
  value: string;
}

/** The parsed form of `ChartJsonText`. */
export interface ChartJson {
  name: string | null;
  initial: string[];
  states: StateJson[];
  datamodel: unknown;
  binding: string;
  version: string;
  xmlns: string;
  script: string | null;
  datamodel_language: string | null;
  extensions?: ExtensionJson[];
}

/** A state of chart JSON. */
export interface StateJson {
  id: string;
  kind: StateKind;
  transitions: TransitionJson[];
  on_entry: unknown[];
  on_exit: unknown[];
  children: StateJson[];
  initial: string[];
  initial_actions: unknown[];
  invokes: unknown[];
  datamodel: unknown;
  donedata: unknown;
  extensions?: ExtensionJson[];
}

/** A transition of chart JSON. */
export interface TransitionJson {
  event: string | null;
  guard: string | null;
  targets: string[];
  transition_type: "external" | "internal";
  actions: unknown[];
  delay?: string;
  quorum?: number;
  extensions?: ExtensionJson[];
  /** How many of the state's children are written before the transition; absent for 0. */
  children_before?: number;
}

/** The kind of a state. */
export type StateKind = "atomic" | "compound" | "parallel" | "final" | { history: "shallow" | "deep" };

/** The parsed form of `IrJsonText`. */
export interface IrEnvelope {
  format: "scxml-ir";
  layout: number;
  fingerprint_version: number;
  fingerprint: string;
  chart: unknown;
}

/** What `Chart.flatten` returns. */
export interface FlatChart {
  states: FlatState[];
  transitions: FlatTransition[];
}

/** A state of `FlatChart`. */
export interface FlatState {
  id: string;
  kind: StateKind;
  parent: string | null;
  initial: boolean;
  depth: number;
}

/** A transition of `FlatChart`. */
export interface FlatTransition {
  source: string;
  target: string;
  event: string | null;
  guard: string | null;
}

/** A difference of two charts, as `Chart.diff` returns it. */
export interface Difference {
  path: string;
  kind: "Changed" | "Added" | "Removed";
  old?: string;
  new?: string;
  value?: string;
}

/** The structured state graph, layout 1 (`STATE_GRAPH_SCHEMA`). */
export interface StateGraph {
  initial: string[];
  nodes: GraphNode[];
  edges: GraphEdge[];
}

/** A node of `StateGraph`: one state. */
export interface GraphNode {
  id: string;
  kind: StateKind;
  parent: string | null;
  depth: number;
  initial: string[];
  history_default: GraphHistoryDefault | null;
  default_for_history: string[];
}

/** A history state's default in `StateGraph`. */
export type GraphHistoryDefault = { kind: "written"; targets: string[] } | { kind: "parents_default" };

/** An edge of `StateGraph`: one transition. */
export interface GraphEdge {
  source: string;
  targets: string[];
  descriptors: EventDescriptor[];
  guard: string | null;
  delay: Duration | null;
  quorum: number | null;
  transition_type: "external" | "internal";
}

/** An event descriptor as the resolved chart stores it. */
export type EventDescriptor = "any" | { prefix: string };

/** A delay as the resolved chart stores it. */
export interface Duration {
  years: number;
  months: number;
  weeks: number;
  days: number;
  hours: number;
  minutes: number;
  seconds: number;
  nanos: number;
}

/** The interpreter's state, which the caller keeps between calls. */
export interface Configuration {
  active: string[];
  history: Record<string, string[]>;
}

/** Guard text to its answer; a guard not named holds. */
export type Guards = Record<string, boolean>;

/**
 * The answer to every quorum, or to each by the transition's position; a
 * transition not named is not met. Required by every simulation call.
 */
export type Quorum = boolean | Record<number, boolean>;

/** What `start`, `step` and `fire` return. */
export interface Step {
  outcome: "taken" | "no_transition" | "halted" | "refused";
  error: Refusal | null;
  configuration: Configuration;
  leaves: string[];
  transitions: number[];
  actions: ActionRef[];
  timers: Timer[];
}

/** An action to run, by its position in the resolved chart's action table. */
export interface ActionRef {
  id: number;
  phase: "exit" | "transition" | "entry";
  state: string;
}

/** A timer to start or cancel. */
export type Timer = { kind: "start"; state: string; transition: number; delay: Duration } | { kind: "cancel"; state: string };

/** What `events` returns. */
export interface Events {
  error: Refusal | null;
  rows: EventRow[];
}

/**
 * A transition an active atomic or final state would try: a transition an
 * ancestor defines has a row for each active leaf below it. `delay` is set
 * for a delayed transition, which `fire` takes when its timer runs out; one
 * with events is also taken by `step` when one of them arrives.
 */
export interface EventRow {
  transition: number;
  state: string;
  source: string;
  descriptors: EventDescriptor[];
  targets: string[];
  delay: Duration | null;
  verdict: "holds" | "blocked" | "shadowed";
  blocked: Blocked | null;
}

/** What blocks a row. */
export type Blocked = { kind: "guard"; guard: string } | { kind: "quorum"; required: number };

// The simulation runs no step whose events only the caller can see: a chart
// whose actions hold a <raise> or an internal <send> below an <if> or a
// <foreach> is refused there with kind "NeedsContent".
