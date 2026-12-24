import ScxmlCore.Renames

/-!
# The flat lists of a chart, and what they still say of it

The crate's `flatten` writes a chart as two lists for display: one row per
state (id, kind, parent, whether the chart enters it first, depth) and one
per transition and target (source, target, event, guard). It takes every
chart and drops the rest: the events a chart raises, the type of a
transition, a compound state's `initial`, a transition without a target, and
which rows were one transition with several targets.

`Chart.flatten` is that listing. `Flat.read` is the chart the lists describe
when nothing was dropped: each row is an external transition with one
target, a compound state enters its first child that is not a history state,
the rows of a history state are its default, and nothing raises an event.

`Chart.flatten_runs`: on a chart where nothing is dropped
(`Chart.Lossless`), the chart read back makes the same runs as the chart.
`ScxmlCore/Examples.lean` has a chart for each thing dropped whose chart read
back makes another run.
-/

namespace ScxmlCore

/-- A state as `flatten` lists it. -/
structure FlatState where
  id : String
  kind : Kind
  parent : Option String
  initial : Bool
  depth : Nat
  deriving Repr, Inhabited, DecidableEq

/-- A transition to one target as `flatten` lists it. -/
structure FlatTransition where
  source : String
  target : String
  descriptors : List Descriptor
  guard : Option String
  deriving Repr, Inhabited, DecidableEq

/-- The two lists. -/
structure Flat where
  states : List FlatState
  transitions : List FlatTransition
  deriving Repr, Inhabited, DecidableEq

namespace Chart

variable (c : Chart)

/-- The rows of the transition `t`: one for each target. -/
def flatRow (t : Nat) : List FlatTransition :=
  (c.tr t).targets.map fun x =>
    ⟨(c.st (c.tr t).source).id, (c.st x).id, (c.tr t).descriptors, (c.tr t).guard⟩

/-- The rows of the state `s`: those of its transitions in the order written,
or of the default a history state writes. -/
def flatRows (s : Nat) : List FlatTransition :=
  match (c.st s).historyDefault with
  | some (.written ts _) => ts.map fun x => ⟨(c.st s).id, (c.st x).id, [], none⟩
  | _ => (c.st s).transitions.flatMap c.flatRow

/-- The row of the state `s`. -/
def flatState (s : Nat) : FlatState :=
  ⟨(c.st s).id, c.kind s, (c.parent s).map fun p => (c.st p).id, c.initial.contains s,
    (c.ancestors s).length⟩

/-- The lists the crate's `flatten` gives. -/
def flatten : Flat :=
  ⟨(List.range c.size).map c.flatState, (List.range c.size).flatMap c.flatRows⟩

end Chart

namespace Flat

variable (f : Flat)

/-- The row of the state at position `s`. -/
def st (s : Nat) : FlatState := f.states.getD s default

/-- The position of the state `id`. -/
def pos (id : String) : Nat := f.states.findIdx (fun s => s.id == id)

/-- Whether the state `id` is a history state. -/
def ofHistory (id : String) : Bool :=
  match (f.st (f.pos id)).kind with
  | .history _ => true
  | _ => false

/-- The rows that are transitions, not defaults of history states. -/
def rows : List FlatTransition := f.transitions.filter (fun t => !f.ofHistory t.source)

/-- The positions at which `p` holds. -/
def those (p : Nat → Bool) : List Nat := (List.range f.states.length).filter p

/-- The children the lists give the state at `s`. -/
def children (s : Nat) : List Nat := f.those fun x => (f.st x).parent == some (f.st s).id

/-- The children that are not history states. -/
def childStates (s : Nat) : List Nat :=
  (f.children s).filter fun x => !f.ofHistory (f.st x).id

/-- The targets the rows of the history state at `s` name. -/
def defaults (s : Nat) : List Nat :=
  f.those fun x => f.transitions.any fun t =>
    t.source == (f.st s).id && t.target == (f.st x).id

/-- The state at `s`, read from the lists. -/
def readState (s : Nat) : State :=
  { id := (f.st s).id
    kind := (f.st s).kind
    parent := (f.st s).parent.map f.pos
    children := f.children s
    initial := if (f.st s).kind == .compound then (f.childStates s).take 1 else []
    transitions := (List.range f.rows.length).filter fun i =>
      (f.rows.getD i default).source == (f.st s).id
    historyDefault :=
      if f.ofHistory (f.st s).id then
        some (if (f.defaults s).isEmpty then .parentsDefault else .written (f.defaults s) [])
      else none }

/-- The chart the lists describe when they drop nothing. -/
def read : Chart :=
  { initial := f.those fun s => (f.st s).initial
    states := ((List.range f.states.length).map f.readState).toArray
    transitions := (f.rows.map fun t =>
      { source := f.pos t.source, descriptors := t.descriptors, guard := t.guard,
        targets := [f.pos t.target] : Transition }).toArray }

end Flat

namespace Chart

variable (c : Chart)

/-- The lists of `flatten` drop nothing a run depends on: nothing raises an
event, every transition names one target, a transition of a compound state
is external, and a compound state enters its first child that is not a
history state. -/
def Lossless : Prop :=
  (∀ s, s < c.size → (c.st s).onEntry = [] ∧ (c.st s).onExit = [] ∧ (c.st s).initialRaises = [] ∧
    (c.historyDefault s).2 = [] ∧
    (c.isCompound s = true → (c.st s).initial = (c.childStates s).take 1)) ∧
  ∀ t, t < c.tsize → (c.tr t).targets.length = 1 ∧ (c.tr t).raises = [] ∧
    (c.isCompound (c.tr t).source = true → (c.tr t).type = .external)

instance : Decidable c.Lossless := by
  unfold Lossless
  infer_instance

/-- `Lossless` as a `Bool`, for `#guard`. -/
def lossless : Bool := decide c.Lossless

/-- The transitions by source state in document order, each state's in the
order written: the order of the rows. -/
def rowOrder : List Nat := (List.range c.size).flatMap fun s => (c.st s).transitions

/-- The position the lists give the transition `t`. -/
def rowAt (t : Nat) : Nat :=
  if t ∈ c.rowOrder then c.rowOrder.idxOf t else c.rowOrder.length + t

/-! ## The chart read back -/

theorem st_default {s : Nat} (h : ¬s < c.size) : c.st s = default := by
  simp only [st, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
  rfl

theorem id_inj (hc : c.WF) {a b : Nat} (ha : a < c.size) (hb : b < c.size)
    (h : (c.st a).id = (c.st b).id) : a = b := by
  have h0 := hc.1
  simp only [chartOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne] at h0
  rcases h0.2 a ha b hb with e | e
  · exact e
  · exact absurd h e

theorem flat_length : c.flatten.states.length = c.size := by simp [flatten]

theorem flat_st {s : Nat} (hs : s < c.size) : c.flatten.st s = c.flatState s := by
  simp [Flat.st, flatten, List.getD_eq_getElem?_getD, hs]

theorem flat_pos (hc : c.WF) {s : Nat} (hs : s < c.size) : c.flatten.pos (c.st s).id = s := by
  have hl : c.flatten.states.length = c.size := c.flat_length
  rw [Flat.pos, List.findIdx_eq (by omega)]
  constructor
  · simp [flatten, flatState]
  · intro j hj
    simp only [flatten, flatState, List.getElem_map, List.getElem_range, beq_eq_false_iff_ne]
    exact fun e => absurd (c.id_inj hc (by omega) hs e) (by omega)

theorem flat_ofHistory (hc : c.WF) {s : Nat} (hs : s < c.size) :
    c.flatten.ofHistory (c.st s).id = c.isHistory s := by
  rw [Flat.ofHistory, c.flat_pos hc hs, c.flat_st hs]
  rfl

theorem flat_those {p : Nat → Bool} {l : List Nat} (hl : l.Pairwise (· < ·))
    (h : ∀ x, x ∈ l ↔ x < c.size ∧ p x = true) : c.flatten.those p = l :=
  sorted_ext (List.pairwise_lt_range.filter _) hl fun x => by
    rw [Flat.those, c.flat_length, List.mem_filter, List.mem_range, h]

theorem children_sorted (hc : c.WF) (s : Nat) : (c.st s).children.Pairwise (· < ·) := by
  by_cases hs : s < c.size
  · have h := c.treeOk_of hc hs
    simp only [treeOk, Bool.and_eq_true] at h
    exact increasing_pairwise h.1.1.2
  · rw [c.children_of_not_lt hs]
    exact .nil

theorem flat_children (hc : c.WF) {s : Nat} (hs : s < c.size) :
    c.flatten.children s = (c.st s).children := by
  refine c.flat_those (c.children_sorted hc s) fun x => ?_
  constructor
  · intro h
    obtain ⟨-, h1, h2⟩ := c.child_facts hc hs h
    exact ⟨h1, by simp [c.flat_st h1, c.flat_st hs, flatState, h2]⟩
  · rintro ⟨h1, h2⟩
    simp only [c.flat_st h1, c.flat_st hs, flatState, beq_iff_eq, Option.map_eq_some_iff] at h2
    obtain ⟨p, hp, e⟩ := h2
    obtain ⟨h3, -, h4⟩ := c.parent_facts hc h1 hp
    rwa [c.id_inj hc (Nat.lt_trans h3 h1) hs e] at h4

theorem flat_childStates (hc : c.WF) {s : Nat} (hs : s < c.size) :
    c.flatten.childStates s = c.childStates s := by
  rw [Flat.childStates, c.flat_children hc hs, childStates]
  refine List.filter_congr fun x hx => ?_
  have h1 := (c.child_facts hc hs hx).2.1
  rw [c.flat_st h1]
  exact congrArg _ (c.flat_ofHistory hc h1)

/-! ### The rows -/

theorem getElem?_idxOf {t : Nat} {l : List Nat} (h : t ∈ l) : l[l.idxOf t]? = some t := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

theorem idxOf_sorted : ∀ {l L : List Nat}, l.Sublist L → L.Nodup →
    (l.map fun t => L.idxOf t).Pairwise (· < ·) := by
  intro l L h
  have shift : ∀ {x : Nat} {l L : List Nat}, x ∉ l →
      (l.map fun t => (x :: L).idxOf t) = (l.map fun t => L.idxOf t).map (· + 1) := by
    intro x l L hx
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have : x ≠ t := fun e => hx (e ▸ ht)
    simp [List.idxOf_cons, this]
  induction h with
  | slnil => exact fun _ => .nil
  | cons x h ih =>
    intro hn
    rw [List.nodup_cons] at hn
    rw [shift fun hx => hn.1 (h.subset hx), List.pairwise_map]
    exact (ih hn.2).imp fun h => by omega
  | cons_cons x h ih =>
    intro hn
    rw [List.nodup_cons] at hn
    rw [List.map_cons, shift fun hx => hn.1 (h.subset hx), List.pairwise_cons]
    refine ⟨fun y hy => ?_, List.pairwise_map.2 ((ih hn.2).imp fun h => by omega)⟩
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    simp

theorem transitions_nodup (hc : c.WF) {s : Nat} (hs : s < c.size) :
    (c.st s).transitions.Nodup := by
  have h := c.treeOk_of hc hs
  simp only [treeOk, Bool.and_eq_true] at h
  exact (increasing_pairwise h.2).imp Nat.ne_of_lt

theorem mem_rowOrder {t : Nat} : t ∈ c.rowOrder ↔ ∃ s, s < c.size ∧ t ∈ (c.st s).transitions := by
  simp [rowOrder]

theorem rowOrder_nodup (hc : c.WF) : c.rowOrder.Nodup := by
  rw [rowOrder, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun s hs => c.transitions_nodup hc (List.mem_range.1 hs), ?_⟩
  refine List.pairwise_lt_range.imp_of_mem fun ha hb hab x hx y hy e => ?_
  have h1 := (c.trans_facts hc (List.mem_range.1 ha) hx).2
  have h2 := (c.trans_facts hc (List.mem_range.1 hb) hy).2
  rw [e, h2] at h1
  omega

theorem rowAt_inj (a b : Nat) (h : c.rowAt a = c.rowAt b) : a = b := by
  unfold rowAt at h
  split at h <;> split at h
  · rename_i ha hb
    have h1 := getElem?_idxOf ha
    rw [h, getElem?_idxOf hb] at h1
    exact (Option.some.inj h1).symm
  · rename_i ha _
    have := List.idxOf_lt_length_of_mem ha
    omega
  · rename_i _ hb
    have := List.idxOf_lt_length_of_mem hb
    omega
  · omega

/-- The row of a transition with one target. -/
def rowOf (t : Nat) : FlatTransition :=
  ⟨(c.st (c.tr t).source).id, (c.st ((c.tr t).targets.headD 0)).id, (c.tr t).descriptors,
    (c.tr t).guard⟩

theorem historyDefault_none (hc : c.WF) {s : Nat} (hs : s < c.size)
    (h : c.isHistory s = false) : (c.st s).historyDefault = none := by
  have h1 := c.kindOk_of hc hs
  simp only [isHistory, kind] at h
  unfold kindOk at h1
  dsimp only at h1
  split at h1 <;> simp_all

theorem history_transitions (hc : c.WF) {s : Nat} (hs : s < c.size)
    (h : c.isHistory s = true) : (c.st s).transitions = [] := by
  have h1 := c.kindOk_of hc hs
  simp only [isHistory, kind] at h
  unfold kindOk at h1
  dsimp only at h1
  split at h1 <;> simp_all

theorem flat_rows (hc : c.WF) (hl : c.Lossless) :
    c.flatten.rows = c.rowOrder.map c.rowOf := by
  rw [Flat.rows, flatten, rowOrder, List.filter_flatMap, List.map_flatMap]
  refine flatMap_congr fun s hs => ?_
  have hs := List.mem_range.1 hs
  have key : ∀ id, (Flat.ofHistory ⟨(List.range c.size).map c.flatState,
      (List.range c.size).flatMap c.flatRows⟩ id) = c.flatten.ofHistory id := fun _ => rfl
  simp only [key]
  cases hh : c.isHistory s with
  | true =>
    have : ∀ t ∈ c.flatRows s, c.flatten.ofHistory t.source = true := by
      intro t ht
      unfold flatRows at ht
      split at ht
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
        exact (c.flat_ofHistory hc hs).trans hh
      · rw [c.history_transitions hc hs hh] at ht
        simp at ht
    rw [c.history_transitions hc hs hh, List.map_nil, List.filter_eq_nil_iff]
    exact fun t ht => by simp [this t ht]
  | false =>
    rw [flatRows, c.historyDefault_none hc hs hh]
    have hrow : ∀ t ∈ (c.st s).transitions, c.flatRow t = [c.rowOf t] := by
      intro t ht
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (hl.2 t (c.trans_facts hc hs ht).1).1
      simp [flatRow, rowOf, hx]
    have hsrc : ∀ t ∈ (c.st s).transitions, c.flatten.ofHistory (c.rowOf t).source = false := by
      intro t ht
      rw [rowOf, (c.trans_facts hc hs ht).2, c.flat_ofHistory hc hs, hh]
    have : (c.st s).transitions.flatMap c.flatRow = (c.st s).transitions.map c.rowOf := by
      generalize (c.st s).transitions = l at hrow
      induction l with
      | nil => rfl
      | cons t l ih =>
        rw [List.flatMap_cons, hrow t (by simp), ih fun u hu => hrow u (by simp [hu])]
        rfl
    rw [this, List.filter_eq_self]
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    simp [hsrc t ht]

theorem row_source (hc : c.WF) {s : Nat} (hs : s < c.size) {r : FlatTransition}
    (h : r ∈ c.flatRows s) : r.source = (c.st s).id := by
  unfold flatRows at h
  split at h
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    rfl
  · obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    rw [(c.trans_facts hc hs ht).2]

/-! What the lists say of one state, field by field. -/

theorem read_parent (hc : c.WF) {s : Nat} (hs : s < c.size) :
    ((c.flatten.st s).parent.map c.flatten.pos) = (c.st s).parent := by
  rw [c.flat_st hs, flatState]
  cases hp : c.parent s with
  | none => exact hp.symm
  | some p =>
    have := (c.parent_facts hc hs hp).1
    simp only [Option.map_some, c.flat_pos hc (Nat.lt_trans this hs)]
    exact hp.symm

theorem read_initial (hc : c.WF) (hl : c.Lossless) {s : Nat} (hs : s < c.size) :
    (if (c.flatten.st s).kind == .compound then (c.flatten.childStates s).take 1
    else []) = (c.st s).initial := by
  have k := c.kindOk_of hc hs
  obtain ⟨-, -, -, -, l5⟩ := hl.1 s hs
  rw [c.flat_st hs, c.flat_childStates hc hs]
  show (if c.isCompound s then _ else _) = _
  split
  · rename_i h
    exact (l5 h).symm
  · rename_i h
    simp only [isCompound, kind, beq_iff_eq] at h
    unfold kindOk at k
    dsimp only at k
    split at k <;> simp_all

theorem read_transitions (hc : c.WF) (hl : c.Lossless) {s : Nat} (hs : s < c.size) :
    ((List.range c.flatten.rows.length).filter fun i =>
    (c.flatten.rows.getD i default).source == (c.flatten.st s).id) =
    (c.st s).transitions.map c.rowAt := by
  have hsub : (c.st s).transitions.Sublist c.rowOrder := by
    obtain ⟨a, b, e⟩ := List.append_of_mem (List.mem_range.2 hs)
    rw [rowOrder, e, List.flatMap_append, List.flatMap_cons]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hat : (c.st s).transitions.map c.rowAt =
      (c.st s).transitions.map fun t => c.rowOrder.idxOf t :=
    List.map_congr_left fun t ht => ite_eq_left (hsub.subset ht)
  rw [hat]
  refine sorted_ext (List.pairwise_lt_range.filter _)
    (idxOf_sorted hsub (c.rowOrder_nodup hc)) fun i => ?_
  rw [c.flat_rows hc hl, List.mem_filter, List.mem_range, List.length_map, List.mem_map,
    c.flat_st hs]
  constructor
  · rintro ⟨hi, h⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi] at h
    obtain ⟨s', hs', ht⟩ := c.mem_rowOrder.1 (List.getElem_mem hi)
    simp only [Option.map_some, Option.getD_some, rowOf, flatState, beq_iff_eq,
      (c.trans_facts hc hs' ht).2] at h
    rw [c.id_inj hc hs' hs h] at ht
    exact ⟨_, ht, (c.rowOrder_nodup hc).idxOf_getElem i hi⟩
  · rintro ⟨t, ht, rfl⟩
    have hm := hsub.subset ht
    refine ⟨List.idxOf_lt_length_of_mem hm, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_idxOf hm]
    simp [rowOf, flatState, (c.trans_facts hc hs ht).2]

/-- The lists hold a row from one state to another exactly when the first state
gives such a row. -/
theorem any_row (hc : c.WF) {s x : Nat} (hs : s < c.size) (hx : x < c.size) :
    (c.flatten.transitions.any fun t =>
      t.source == (c.flatten.st s).id && t.target == (c.flatten.st x).id) = true ↔
      ∃ r ∈ c.flatRows s, r.target = (c.st x).id := by
  rw [c.flat_st hs, c.flat_st hx, List.any_eq_true]
  simp only [flatten, List.mem_flatMap, List.mem_range, flatState, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨s', hs', hr⟩, h1, h2⟩
    rw [c.row_source hc hs' hr] at h1
    exact ⟨r, c.id_inj hc hs' hs h1 ▸ hr, h2⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, ⟨s, hs, hr⟩, c.row_source hc hs hr, h⟩

/-- The targets of a written default are states of the chart, in document
order. -/
theorem written_targets (hc : c.WF) {s : Nat} (hs : s < c.size) (hh : c.isHistory s = true)
    {ts : List Nat} {rs : List String} (h : (c.st s).historyDefault = some (.written ts rs)) :
    ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ x ∈ ts, x < c.size := by
  have k := c.kindOk_of hc hs
  obtain ⟨p, hp⟩ := c.hist_parent hc hs hh
  simp only [isHistory, kind] at hh
  unfold kindOk at k
  dsimp only at k
  split at k <;> simp_all [show (c.st s).parent = some p from hp]
  have := k.2.1.2
  simp only [targetList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact ⟨increasing_pairwise this.1.2, this.1.1⟩

theorem read_default (hc : c.WF) (hl : c.Lossless) {s : Nat} (hs : s < c.size) :
    (if c.flatten.ofHistory (c.flatten.st s).id then
      some (if (c.flatten.defaults s).isEmpty then HistoryDefault.parentsDefault
        else .written (c.flatten.defaults s) [])
    else none) = (c.st s).historyDefault := by
  have k := c.kindOk_of hc hs
  obtain ⟨-, -, -, l4, -⟩ := hl.1 s hs
  rw [c.flat_st hs]
  show (if c.flatten.ofHistory (c.st s).id then _ else _) = _
  rw [c.flat_ofHistory hc hs]
  cases hh : c.isHistory s with
  | false => exact (c.historyDefault_none hc hs hh).symm
  | true =>
    cases h : (c.st s).historyDefault with
    | none =>
      simp only [isHistory, kind] at hh
      unfold kindOk at k
      dsimp only at k
      split at k <;> simp_all
    | some D =>
      cases D with
      | parentsDefault =>
        have : c.flatten.defaults s = [] := c.flat_those .nil fun x => by
          simp only [List.not_mem_nil, false_iff, not_and, Bool.not_eq_true]
          intro hx
          rw [← Bool.not_eq_true, c.any_row hc hs hx]
          rintro ⟨r, hr, -⟩
          rw [flatRows, h, c.history_transitions hc hs hh] at hr
          simp at hr
        simp [this]
      | written ts rs =>
        obtain ⟨d1, d2, d3⟩ := c.written_targets hc hs hh h
        have hrs : rs = [] := by simpa [historyDefault, h] using l4
        have : c.flatten.defaults s = ts := c.flat_those d2 fun x => by
          constructor
          · intro hx
            refine ⟨d3 x hx, (c.any_row hc hs (d3 x hx)).2 ?_⟩
            rw [flatRows, h]
            exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨hx, h2⟩
            obtain ⟨r, hr, e⟩ := (c.any_row hc hs hx).1 h2
            rw [flatRows, h] at hr
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
            exact c.id_inj hc (d3 y hy) hx e ▸ hy
        simp [this, hrs, d1]

/-- The state read back is the state, its transitions at the positions of
their rows. -/
theorem read_st (hc : c.WF) (hl : c.Lossless) (s : Nat) : c.flatten.read.st s =
    { c.st s with transitions := (c.st s).transitions.map c.rowAt } := by
  by_cases hs : s < c.size
  · have e1 : c.flatten.read.st s = c.flatten.readState s := by
      simp [Flat.read, st, Array.getD_eq_getD_getElem?, c.flat_length, hs]
    have k := c.kindOk_of hc hs
    obtain ⟨l1, l2, l3, l4, l5⟩ := hl.1 s hs
    rw [e1, Flat.readState, c.read_parent hc hs, c.read_initial hc hl hs,
      c.read_transitions hc hl hs, c.read_default hc hl hs, c.flat_children hc hs, c.flat_st hs]
    cases h : c.st s
    simp_all [flatState, kind]
  · rw [c.st_default hs]
    have : ¬s < c.flatten.read.size := by
      simpa [Flat.read, size, c.flat_length] using hs
    rw [st_default _ this]
    rfl

theorem read_size : c.flatten.read.size = c.size := by
  simp [Flat.read, size, c.flat_length]

/-- The transition read back is the transition, external and without raises. -/
theorem read_tr (hc : c.WF) (hl : c.Lossless) {s t : Nat} (ht : t ∈ (c.st s).transitions) :
    c.flatten.read.tr (c.rowAt t) = { c.tr t with type := .external } := by
  have hs : s < c.size := by
    apply Classical.byContradiction
    intro hs
    rw [c.st_default hs] at ht
    cases ht
  have hm : t ∈ c.rowOrder := c.mem_rowOrder.2 ⟨s, hs, ht⟩
  obtain ⟨h1, h2⟩ := c.trans_facts hc hs ht
  obtain ⟨l1, l2, -⟩ := hl.2 t h1
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 l1
  have hxl : x < c.size := c.transition_target_lt hc h1 (by simp [hx])
  have e : c.flatten.read.tr (c.rowAt t) =
      { source := c.flatten.pos (c.rowOf t).source, descriptors := (c.rowOf t).descriptors,
        guard := (c.rowOf t).guard, targets := [c.flatten.pos (c.rowOf t).target] } := by
    rw [tr, Flat.read, c.flat_rows hc hl, rowAt, ite_eq_left hm]
    simp [Array.getD_eq_getD_getElem?, getElem?_idxOf hm]
  rw [e]
  simp only [rowOf, hx, List.headD_cons, h2, c.flat_pos hc hs, c.flat_pos hc hxl]
  simp_all

/-- **The chart read back from the lists is the chart**, its transitions in
the order of the rows, when the lists drop nothing. -/
theorem flatten_renames (hc : c.WF) (hl : c.Lossless) :
    Renames c c.flatten.read (fun s => s) c.rowAt := by
  have h := c.read_st hc hl
  have hkind : ∀ s, c.flatten.read.kind s = c.kind s := fun s => by simp only [kind, h]
  have hhist : ∀ s, c.flatten.read.isHistory s = c.isHistory s := fun s => by
    simp only [isHistory, hkind]
  have hpar : ∀ s, c.flatten.read.isParallel s = c.isParallel s := fun s => by
    simp only [isParallel, hkind]
  have hparent : ∀ s, c.flatten.read.parent s = c.parent s := fun s => by simp only [parent, h]
  have hchild : ∀ s, c.flatten.read.childStates s = c.childStates s := fun s => by
    simp only [childStates, h, hhist]
  have hdef : ∀ s, c.flatten.read.historyDefault s = c.historyDefault s := fun s => by
    simp only [historyDefault, parentsDefault, h, hparent, hpar, hchild,
      show c.flatten.read.isHistory = c.isHistory from funext hhist]
  have hsize : ∀ {s t : Nat}, t ∈ (c.st s).transitions → s < c.size := fun {s t} ht => by
    apply Classical.byContradiction
    intro hs
    rw [c.st_default hs] at ht
    cases ht
  exact {
    inj := fun _ _ h => h
    tinj := c.rowAt_inj
    onto := fun x => ⟨x, rfl⟩
    lt := fun s => by rw [c.read_size]
    size := c.read_size
    id := fun s => by rw [h]
    kind := hkind
    parent := fun s => by rw [hparent]; cases c.parent s <;> rfl
    up := fun s p hp => c.parent_lt hc hp
    children := fun s => by rw [h, List.map_id']
    regions := fun s _ => by rw [hchild, List.map_id']
    first := by
      rw [List.map_id']
      have h0 := hc.1
      simp only [chartOk, targetList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h0
      refine c.flat_those (increasing_pairwise h0.1.1.2.1.2) fun x => ?_
      constructor
      · intro hx
        have := h0.1.1.2.1.1 x hx
        exact ⟨this, by simpa [c.flat_st this, flatState] using hx⟩
      · rintro ⟨hx, h⟩
        simpa [c.flat_st hx, flatState] using h
    initial := fun s => by rw [h, List.map_id']
    default := fun s _ => by rw [hdef, List.map_id']
    content := fun s => by rw [hdef]
    contentOrder := fun _ _ hab _ _ _ => hab
    onEntry := fun s => by rw [h]
    onExit := fun s => by rw [h]
    initialRaises := fun s => by rw [h]
    transitions := fun s => by rw [h]
    source := fun s t ht => by rw [c.read_tr hc hl ht]
    descriptors := fun s t ht => by rw [c.read_tr hc hl ht]
    guard := fun s t ht => by rw [c.read_tr hc hl ht]
    targets := fun s t ht => by rw [c.read_tr hc hl ht, List.map_id']
    raises := fun s t ht => by rw [c.read_tr hc hl ht]
    type := fun s t ht hcomp => by
      rw [c.read_tr hc hl ht, (hl.2 t (c.trans_facts hc (hsize ht) ht).1).2.2 hcomp] }

/-- **The chart read back from the lists takes the steps the chart takes**,
when the lists drop nothing: for the same guards, bound and events, after the
start and after each event the configuration, the record, the count of
microsteps and whether the run halted or hit the bound are the same, and
each microstep takes the same transitions, exits the same states and enters
the same states, in the same order. -/
theorem flatten_runs (hc : c.WF) (hl : c.Lossless) (g : Guards) (bound : Nat)
    (events : List (Guards × String)) :
    (c.flatten.read.runs g bound events).length = (c.runs g bound events).length ∧
      ∀ (i : Nat) (r' r : Run), (c.flatten.read.runs g bound events)[i]? = some r' →
        (c.runs g bound events)[i]? = some r →
          r'.config = r.config ∧ (∀ h, r'.history.get? h = r.history.get? h) ∧
          r'.microsteps = r.microsteps ∧ r'.halted = r.halted ∧ r'.livelock = r.livelock ∧
          r'.trace = r.trace.map fun m => { m with transitions := m.transitions.map c.rowAt } := by
  have hk : ∀ p, c.Reaches p → KeepsOrder c (fun s => s) c.rowAt p.config := fun p _ =>
    ⟨fun _ _ _ _ h => h, fun _ _ _ _ a _ _ _ t ht _ _ _ h _ => by
      have hs : a < c.size := by
        apply Classical.byContradiction
        intro hs
        rw [c.st_default hs] at ht
        cases ht
      exact absurd (hl.2 t (c.trans_facts hc hs ht).1).2.1 h⟩
  obtain ⟨h1, h2⟩ := (c.flatten_renames hc hl).runs hc hk g bound events
  refine ⟨h1, fun i r' r e1 e2 => ?_⟩
  have h := h2 i r' r e1 e2
  refine ⟨h.config.trans (List.map_id' _), fun k => (h.history k).trans ?_, h.microsteps, ?_,
    h.livelock, h.trace.trans (List.map_congr_left fun m _ => ?_)⟩
  · simp [show (List.map fun s : Nat => s) = _root_.id from funext List.map_id']
  · rw [Run.halted, Run.halted, h.running, h.livelock, h.outOfFuel]
  · simp [Micro.moved]

end Chart
end ScxmlCore
