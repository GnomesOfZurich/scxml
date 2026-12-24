import ScxmlCore.Graph

/-!
# The graph of the crate, on every well-formed chart

The crate's interpreter refuses a microstep that would end in a configuration
that is not legal, or that takes a row with a target below another one, each
history state replaced (`Chart.Accepts`), and its search leaves such a move
out. `Chart.legalGraph`
(`ScxmlCore/Graph.lean`) is that search. This module proves what it holds on
every chart that is `Chart.WF`, with no condition on the lists that name
history states, for the runs the interpreter takes: those whose every
microstep it accepts (`Chart.LegalReaches`).

- `Chart.legalGraph_microstep`: each microstep of such a run is a walk along
  the edges, one for each transition it takes.
- `Chart.legalGraph_edge`: a microstep that takes one transition is an edge.
  On a chart without parallel states every microstep takes one
  (`Chart.select_one`), so there every microstep is an edge.
- `Chart.not_mem_neverActive`: a state outside every node, which is what the
  crate's `reachable` leaves out, is never entered.
- `Chart.reaches_legal_of_graph`: when the search that also takes the illegal
  moves ends and finds none, every run of the chart stays legal, whether or
  not the chart is `Chart.HistorySeparated`.
- `Chart.accepts_of_graph`: when moreover no move goes by a row with a target
  below another one, the interpreter refuses no microstep.
-/

namespace ScxmlCore
namespace Chart

variable (c : Chart)

/-- The pairs a run of the interpreter reaches: the first entry, when it is
legal, then any microstep it accepts from a pair that has not halted, for
some event, or none, and some guards. The interpreter refuses the others as
`StepError::IllegalEntry`. -/
inductive LegalReaches : Pair → Prop where
  | first : c.Legal c.firstEntry.config → LegalReaches c.firstEntry.pair
  | micro {p : Pair} (g : Guards) (ev : Option String) :
      LegalReaches p → c.halted p.config = false →
      c.select g p.config p.history ev ≠ [] →
      c.Accepts p (c.select g p.config p.history ev) →
      LegalReaches (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).pair

variable {c}

theorem LegalReaches.reaches {p : Pair} (h : c.LegalReaches p) : c.Reaches p := by
  induction h with
  | first => exact .first
  | micro g ev _ hh hs _ ih => exact .micro g ev ih hh hs

variable (c)

theorem firstEntry_kept (h : c.Legal c.firstEntry.config) : c.Kept c.firstEntry.pair := by
  obtain ⟨-, f2, f3⟩ := c.enterStates_config { config := [], history := [] }
    (c.entrySet [] [({ source := 0, targets := c.initial }, .root)])
  have e : c.firstEntry.history = [] := f3
  exact ⟨h, f2 List.Pairwise.nil, by
    show c.RecordGood c.firstEntry.history
    rw [e]
    exact c.recordGood_nil, by
    show c.NestInv c.firstEntry.config c.firstEntry.history
    rw [e]
    exact c.nestInv_nil _, by
    show c.firstEntry.history.Keyed
    rw [e]
    exact List.Pairwise.nil⟩

theorem LegalReaches.kept (hwf : c.WF) {p : Pair} (h : c.LegalReaches p) : c.Kept p := by
  induction h with
  | first h => exact c.firstEntry_kept h
  | micro g ev _ _ _ hl ih =>
    exact ih.taken_of_legal c hwf (fun _ hi => c.select_source hwf ih.legal hi)
      (c.select_conflictFree g _ _ ev) hl.1

/-- On a chart that is `HistorySeparated` the interpreter refuses nothing:
every run is one of its runs. -/
theorem legalReaches_iff (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} :
    c.LegalReaches p ↔ c.Reaches p := by
  refine ⟨LegalReaches.reaches, fun h => ?_⟩
  induction h with
  | first => exact .first (c.reaches_legal hwf hsep .first)
  | micro g ev hp hh hs ih =>
    exact .micro g ev ih hh hs ⟨c.reaches_legal hwf hsep (.micro g ev hp hh hs), fun i hi => by
      rw [c.taken_history (hp.kept c hwf hsep).sorted]
      exact (hsep.meetsApart c hwf _ hp hh g ev).nests_false hi⟩

/-! ## The nodes and the edges -/

theorem legalGraph_eq (h : c.Legal c.firstEntry.config) (bound : Nat) : c.legalGraph bound =
    searchFrom c.legalMoves bound (max bound 1 + 1) 0 { nodes := [c.firstEntry.pair] } := by
  rw [legalGraph, ite_eq_left ((c.legal_iff _).2 h)]

/-- A path of moves through legal configurations is a walk in a complete
graph. -/
theorem legalGraph_path (hf : c.Legal c.firstEntry.config) {bound : Nat}
    (h : (c.legalGraph bound).complete = true) {p q : Pair} {ts : List Nat}
    (hp : c.LegalPath p ts q) : ∀ {i : Nat}, (c.legalGraph bound).nodes[i]? = some p →
      ∃ j : Nat, (c.legalGraph bound).nodes[j]? = some q ∧ (c.legalGraph bound).Walk i ts j := by
  rw [c.legalGraph_eq hf] at h ⊢
  induction hp with
  | nil => exact fun hi => ⟨_, hi, .nil _⟩
  | cons hm _ ih =>
    intro i hi
    obtain ⟨j, hj, he⟩ := (searchFrom_facts c.legalMoves bound _ 0 _).2 h i _ (Nat.zero_le i) hi _ hm
    obtain ⟨k, hk, hw⟩ := ih hj
    exact ⟨k, hk, .cons he hw⟩

theorem LegalReaches.first_legal {p : Pair} (h : c.LegalReaches p) :
    c.Legal c.firstEntry.config := by
  induction h with
  | first h => exact h
  | micro _ _ _ _ _ _ ih => exact ih

/-- **Every microstep is a walk**, on every well-formed chart: each microstep
the interpreter takes from a pair its runs reach leads along the edges of the
complete graph, one for each transition it takes, those without a target
first. -/
theorem legalGraph_microstep (hwf : c.WF) {bound : Nat}
    (h : (c.legalGraph bound).complete = true) {p : Pair} (hp : c.LegalReaches p)
    (hh : c.halted p.config = false) (g : Guards) (ev : Option String)
    (hl : c.Accepts p (c.select g p.config p.history ev))
    {i : Nat} (hi : (c.legalGraph bound).nodes[i]? = some p) :
    ∃ j : Nat, (c.legalGraph bound).nodes[j]? =
        some (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).pair ∧
      (c.legalGraph bound).Walk i (c.oneByOne (c.select g p.config p.history ev)) j :=
  c.legalGraph_path (hp.first_legal c) h
    ((c.microstep_paths hwf (hp.kept c hwf) hh g ev hl.1).2 hl) hi

/-- **Every pair the interpreter reaches is a node** of the complete graph, on
every well-formed chart. -/
theorem legalGraph_reaches (hwf : c.WF) {bound : Nat}
    (h : (c.legalGraph bound).complete = true) {p : Pair} (hp : c.LegalReaches p) :
    ∃ i : Nat, (c.legalGraph bound).nodes[i]? = some p := by
  induction hp with
  | first hf =>
    rw [c.legalGraph_eq hf]
    exact ⟨0, (searchFrom_facts c.legalMoves bound _ 0 _).1.1 0 _ rfl⟩
  | micro g ev hp hh _ hl ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj, -⟩ := c.legalGraph_microstep hwf h hp hh g ev hl hi
    exact ⟨j, hj⟩

/-- One transition, one by one. -/
theorem oneByOne_single (t : Nat) : c.oneByOne [t] = [t] := by
  unfold oneByOne
  cases h : (c.tr t).targets.isEmpty <;> simp [h]

/-- **A microstep that takes one transition is an edge**, labelled by it, on
every well-formed chart. -/
theorem legalGraph_edge (hwf : c.WF) {bound : Nat}
    (h : (c.legalGraph bound).complete = true) {p : Pair} (hp : c.LegalReaches p)
    (hh : c.halted p.config = false) {g : Guards} {ev : Option String} {t : Nat}
    (ht : c.select g p.config p.history ev = [t])
    (hl : c.Accepts p [t])
    {i : Nat} (hi : (c.legalGraph bound).nodes[i]? = some p) :
    ∃ j : Nat, (c.legalGraph bound).nodes[j]? =
        some (c.microstepCore (Run.ofPair p) ev [t]).pair ∧
      ⟨i, j, t⟩ ∈ (c.legalGraph bound).edges := by
  have := c.legalGraph_microstep hwf h hp hh g ev (by rw [ht]; exact hl) hi
  rw [ht, c.oneByOne_single] at this
  obtain ⟨j, hj, hw⟩ := this
  cases hw with
  | cons he hw' =>
    cases hw'
    exact ⟨j, hj, he⟩

/-- The selection keeps no more transitions than it is given. -/
theorem removeConflicting_length (cfg : List Nat) (r : Record) (ts : List Nat) :
    (c.removeConflicting cfg r ts).length ≤ ts.length := by
  have : ∀ (ts kept : List Nat), (ts.foldl (fun kept t1 =>
      match c.preempts cfg r t1 kept with
      | none => kept
      | some gone => kept.filter (fun t => !gone.contains t) ++ [t1]) kept).length ≤
      kept.length + ts.length := by
    intro ts
    induction ts with
    | nil => exact fun kept => Nat.le_refl _
    | cons t1 ts ih =>
      intro kept
      rw [List.foldl_cons]
      refine Nat.le_trans (ih _) ?_
      rw [List.length_cons]
      split
      · omega
      · rename_i gone _
        have := List.length_filter_le (fun t => !gone.contains t) kept
        simp only [List.length_append, List.length_singleton]
        omega
  have := this ts []
  rw [List.length_nil, Nat.zero_add] at this
  exact this

/-- **Without a parallel state a microstep takes one transition**: no two
atomic states are active together, and each selects at most one. So on such
a chart every microstep is an edge (`legalGraph_edge`). -/
theorem select_one (hwf : c.WF) (hnp : ∀ s, s < c.size → c.isParallel s = false) {p : Pair}
    (hp : c.Kept p) (g : Guards) (ev : Option String)
    (hne : c.select g p.config p.history ev ≠ []) :
    ∃ t, c.select g p.config p.history ev = [t] := by
  have atoms : ∀ x ∈ p.config.filter c.isAtomic, ∀ y ∈ p.config.filter c.isAtomic, x = y := by
    intro x hx y hy
    obtain ⟨hx, hxa⟩ := List.mem_filter.1 hx
    obtain ⟨hy, hya⟩ := List.mem_filter.1 hy
    refine Classical.byContradiction fun hxy => ?_
    obtain ⟨n, hn, hpar⟩ := c.commonParallel_iff.1 (hp.legal.apart_atomic hwf hx hy hxa hya hxy).2.2
    have hnx := (c.nearestCommon_spec hn).1
    rw [hnp n (Nat.lt_trans (c.lt_of_mem_ancestors hnx) (hp.legal.states x hx).1)] at hpar
    cases hpar
  have short : (p.config.filter c.isAtomic).length ≤ 1 := by
    have hs := hp.sorted.filter c.isAtomic
    match hl : p.config.filter c.isAtomic with
    | [] => simp
    | [_] => simp
    | x :: y :: l =>
      rw [hl] at atoms hs
      have e := atoms x (by simp) y (by simp)
      have := (List.pairwise_cons.1 hs).1 y (by simp)
      omega
  have le : (c.select g p.config p.history ev).length ≤ 1 := by
    have h1 := (c.enabled_sublist g p.config ev).length_le
    have h2 := List.length_filterMap_le (c.firstEnabled g ev) (p.config.filter c.isAtomic)
    have h3 := c.removeConflicting_length p.config p.history (c.enabled g p.config ev)
    exact Nat.le_trans h3 (Nat.le_trans h1 (Nat.le_trans h2 short))
  match hs : c.select g p.config p.history ev with
  | [] => exact absurd hs hne
  | [t] => exact ⟨t, rfl⟩
  | _ :: _ :: _ => simp [hs] at le

/-! ## The graph holds nothing else -/

/-- Each edge is a move to a legal configuration, each node is legal and is at
the end of a path of such moves from the first entry; complete or not. -/
theorem legalGraph_sound (bound : Nat) :
    (∀ e ∈ (c.legalGraph bound).edges, ∃ p q, (c.legalGraph bound).nodes[e.source]? = some p ∧
      (c.legalGraph bound).nodes[e.target]? = some q ∧ (e.transition, q) ∈ c.legalMoves p) ∧
    ∀ p ∈ (c.legalGraph bound).nodes, c.Legal p.config ∧
      ∃ ts, c.LegalPath c.firstEntry.pair ts p := by
  by_cases hf : c.Legal c.firstEntry.config
  · rw [c.legalGraph_eq hf]
    obtain ⟨h1, h2⟩ := searchFrom_sound c.legalMoves
      (fun p => c.Legal p.config ∧ ∃ ts, c.LegalPath c.firstEntry.pair ts p)
      (fun p t q ⟨_, ts, hp⟩ hm => ⟨(c.mem_legalMoves.1 hm).2.1, _, hp.append (.cons hm (.nil _))⟩)
      ⟨hf, _, .nil _⟩ bound (max bound 1 + 1)
    exact ⟨h1, h2⟩
  · rw [legalGraph, ite_eq_right fun h => hf ((c.legal_iff _).1 h)]
    exact ⟨fun _ h => by (cases h), fun _ h => by (cases h)⟩

/-! ## The states the search never finds active -/

/-- The states of the graph's nodes, in document order: what the crate's
`reachable` answers. -/
def everActive (bound : Nat) : List Nat :=
  (List.range c.size).filter fun s => (c.legalGraph bound).nodes.any fun p => p.config.contains s

/-- The states that are not history states and that no node holds, in document
order: those the crate's `reachable` leaves out. -/
def neverActive (bound : Nat) : List Nat :=
  (List.range c.size).filter fun s => !c.isHistory s && !(c.everActive bound).contains s

theorem mem_everActive {bound s : Nat} : s ∈ c.everActive bound ↔
    ∃ p ∈ (c.legalGraph bound).nodes, s ∈ p.config := by
  simp only [everActive, List.mem_filter, List.mem_range, List.any_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨p, hp, hs⟩
  exact (((c.legalGraph_sound bound).2 p hp).1.states s hs).1

/-- **What the search leaves out is never entered**, on every well-formed
chart whose search ends: a state no node holds is in no configuration a run
of the interpreter reaches. -/
theorem not_mem_neverActive (hwf : c.WF) {bound : Nat}
    (h : (c.legalGraph bound).complete = true) {p : Pair} (hp : c.LegalReaches p) {s : Nat}
    (hs : s ∈ p.config) : s ∉ c.neverActive bound := by
  obtain ⟨i, hi⟩ := c.legalGraph_reaches hwf h hp
  have := c.mem_everActive.2 ⟨p, List.mem_of_getElem? hi, hs⟩
  simp [neverActive, this]

theorem moves_ok (hwf : c.WF) {p q : Pair} {t : Nat} (h : (t, q) ∈ c.moves p)
    (hp : (∀ x ∈ p.config, c.InClosure x) ∧ c.RecordOk p.history) :
    (∀ x ∈ q.config, c.InClosure x) ∧ c.RecordOk q.history := by
  obtain ⟨-, ⟨s, hs, ht⟩, rfl⟩ := c.mem_moves.1 h
  unfold moved
  split
  · exact hp
  · have := c.microstepCore_ok hwf (c.ofPair_ok hp.1 hp.2) none (ts := [t])
      fun i hi => List.mem_singleton.1 hi ▸ ⟨s, hp.1 s hs, ht⟩
    exact ⟨this.config, this.history⟩

/-- **The search finds no state the validator reports**: the validator's
closure holds every state of every node, so a state it reports Unreachable is
one the search leaves out. The converse does not hold: the closure is the
coarser of the two (`ScxmlCore/Examples.lean`, "The graph"). -/
theorem unreachable_neverActive (hwf : c.WF) (bound : Nat) :
    ∀ s ∈ c.unreachable, s ∈ c.neverActive bound := by
  intro s hs
  simp only [unreachable, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hs
  simp only [neverActive, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨hs.1, hs.2.1, fun h => hs.2.2 ((c.mem_closure_iff hwf).2 ?_)⟩
  obtain ⟨p, hp, hsp⟩ := c.mem_everActive.1 h
  obtain ⟨-, ts, hpath⟩ := (c.legalGraph_sound bound).2 p hp
  have : ∀ {p q : Pair} {ts : List Nat}, c.Path p ts q →
      ((∀ x ∈ p.config, c.InClosure x) ∧ c.RecordOk p.history) →
      (∀ x ∈ q.config, c.InClosure x) ∧ c.RecordOk q.history := by
    intro p q ts h
    induction h with
    | nil => exact id
    | cons hm _ ih => exact fun h => ih (c.moves_ok hwf hm h)
  exact (this hpath.path (c.reaches_ok hwf .first)).1 s hsp

/-! ## A chart checked by its graph -/

/-- Transitions a microstep can take together, from a pair of a set that every
move stays in and that holds legal configurations only, lead to a kept
pair. -/
theorem together_kept_of_nodes (hwf : c.WF) {N : Pair → Prop}
    (hN : ∀ q, N q → c.Legal q.config) (hm : ∀ p t q, N p → (t, q) ∈ c.moves p → N q) :
    ∀ {ts : List Nat} {p : Pair}, c.Kept p → N p → c.Together p ts →
      (ts ≠ [] → c.halted p.config = false) → c.Kept (c.taken p ts)
  | [], p, hp, _, _, _ => by rw [c.taken_nil hp.sorted]; exact hp
  | a :: ts, p, hp, hNp, h, hh => by
    have hmem : a ∈ a :: ts := List.mem_cons_self ..
    have hh := hh (List.cons_ne_nil _ _)
    have one : c.Together p [a] := ⟨fun i hi => List.mem_singleton.1 hi ▸ h.targets a hmem,
      fun i hi => List.mem_singleton.1 hi ▸ h.source a hmem, List.pairwise_singleton _ _⟩
    have hmove := c.move_of_source hwf hh (h.source a hmem)
    rw [moved, ite_eq_right (by simpa using h.targets a hmem)] at hmove
    have hN1 := hm p a _ hNp hmove
    have hl1 := hN _ hN1
    obtain ⟨rest, e⟩ := c.microstep_split_of_legal hwf hp h hl1
    rw [← e]
    refine together_kept_of_nodes hwf hN hm (hp.taken_of_legal c hwf one.source one.free hl1) hN1
      rest fun hne => c.halted_taken hwf hp one hh fun i d hi => ?_
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
    have hb' := List.mem_cons_of_mem a hb
    obtain ⟨d', hd'⟩ := c.exists_domain hwf p.history (h.source b hb').2 (h.targets b hb')
    obtain ⟨hi1, hi2⟩ := hi
    cases List.mem_singleton.1 hi1
    obtain ⟨a1, -, e1, -⟩ := (List.pairwise_cons.1 (h.apart c hwf hp)).1 b hb d d' hi2 hd'
    exact ⟨a1, e1⟩

/-- **A graph without an illegal node proves the runs legal.** On a
well-formed chart, when the search that takes every move, those that end in
an illegal configuration too, ends within its bound and every node it finds
is legal, every configuration a run reaches is legal and is a node. It asks
nothing of the lists that name history states, so it covers charts that are
not `HistorySeparated`. -/
theorem reaches_legal_of_graph (hwf : c.WF) {bound : Nat}
    (h : (c.graph bound).complete = true)
    (hl : ∀ q ∈ (c.graph bound).nodes, c.Legal q.config) {p : Pair} (hp : c.Reaches p) :
    c.Legal p.config ∧ ∃ i : Nat, (c.graph bound).nodes[i]? = some p := by
  suffices c.Kept p ∧ ∃ i : Nat, (c.graph bound).nodes[i]? = some p from ⟨this.1.legal, this.2⟩
  have hf := hl _ (List.mem_of_getElem? (c.graph_first bound))
  induction hp with
  | first => exact ⟨c.firstEntry_kept hf, 0, c.graph_first bound⟩
  | @micro p g ev _ hh _ ih =>
    obtain ⟨hk, i, hi⟩ := ih
    have hsrc := fun i (hi : i ∈ c.select g p.config p.history ev) =>
      c.select_source hwf hk.legal hi
    have hk' : c.Kept (c.taken p (c.select g p.config p.history ev)) := by
      rw [c.taken_targeted hk.sorted]
      refine c.together_kept_of_nodes hwf (N := fun q => ∃ i : Nat,
          (c.graph bound).nodes[i]? = some q) (fun q ⟨i, hi⟩ => hl q (List.mem_of_getElem? hi))
        (fun q t q' ⟨i, hi⟩ hm => let ⟨j, hj, _⟩ := c.graph_moves h hi hm; ⟨j, hj⟩)
        hk ⟨i, hi⟩ ⟨fun i hi => ?_, fun i hi => hsrc i (List.mem_filter.1 hi).1,
          (c.select_conflictFree g _ _ ev).filter _⟩ fun _ => hh
      simpa using (List.mem_filter.1 hi).2
    obtain ⟨j, hj, -⟩ := c.graph_path h (c.microstep_paths hwf hk hh g ev hk'.legal).1 hi
    exact ⟨hk', j, hj⟩

/-- **A graph whose every move the crate takes proves that it refuses
nothing.** When the search that takes every move ends within its bound, every
node it finds is legal, and no move of a node goes by a row with a target
below another one, the interpreter accepts every microstep of every run. It
asks nothing of the lists that name history states. -/
theorem accepts_of_graph (hwf : c.WF) {bound : Nat} (h : (c.graph bound).complete = true)
    (hl : ∀ q ∈ (c.graph bound).nodes, c.Legal q.config ∧
      ∀ m ∈ c.moves q, c.nests m.2.history (c.tr m.1).targets = false) {p : Pair}
    (hp : c.Reaches p) : c.LegalReaches p ∧ (c.halted p.config = false →
      ∀ g ev, c.Accepts p (c.select g p.config p.history ev)) := by
  have legal := fun q hq => (hl q hq).1
  have accepts : ∀ {p : Pair}, c.Reaches p → c.Kept p → c.halted p.config = false →
      ∀ g ev, c.select g p.config p.history ev ≠ [] →
        c.Accepts p (c.select g p.config p.history ev) := fun {p} hp hk hh g ev hne => by
    have hl' := (c.reaches_legal_of_graph hwf h legal (.micro g ev hp hh hne)).1
    have hsrc := fun i (hi : i ∈ c.select g p.config p.history ev) =>
      c.select_source hwf hk.legal hi
    refine ⟨hl', fun i hi => ?_⟩
    have hl' : c.Legal (c.taken p (c.select g p.config p.history ev)).config := hl'
    rw [c.taken_targeted hk.sorted] at hl' ⊢
    obtain ⟨h1, h2⟩ := c.together_paths hwf hk
      ⟨fun i hi => by simpa using (List.mem_filter.1 hi).2,
        fun i hi => hsrc i (List.mem_filter.1 hi).1,
        (c.select_conflictFree g _ _ ev).filter _⟩ (fun _ => hh) hl'
    have taken : ∀ {q r : Pair} {ts : List Nat}, c.Path q ts r →
        (∃ i : Nat, (c.graph bound).nodes[i]? = some q) → c.LegalPath q ts r := by
      intro q r ts hpath
      induction hpath with
      | nil => exact fun _ => .nil _
      | cons hm _ ih =>
        rintro ⟨i, hi⟩
        obtain ⟨j, hj, -⟩ := c.graph_moves h hi hm
        exact .cons (c.mem_legalMoves.2 ⟨hm, legal _ (List.mem_of_getElem? hj),
          (hl _ (List.mem_of_getElem? hi)).2 _ hm⟩) (ih ⟨j, hj⟩)
    cases he : (c.tr i).targets.isEmpty with
    | true =>
      rw [List.isEmpty_iff.1 he]
      exact c.nests_nil _
    | false =>
      exact h2.2 (taken h1 (c.reaches_legal_of_graph hwf h legal hp).2) i
        (List.mem_filter.2 ⟨hi, by simp [he]⟩)
  have hr : c.LegalReaches p := by
    induction hp with
    | first => exact .first (legal _ (List.mem_of_getElem? (c.graph_first bound)))
    | micro g ev hp hh hs ih => exact .micro g ev ih hh hs (accepts hp (ih.kept c hwf) hh g ev hs)
  refine ⟨hr, fun hh g ev => ?_⟩
  by_cases hs : c.select g p.config p.history ev = []
  · rw [hs]
    refine ⟨?_, fun _ hi => by cases hi⟩
    rw [c.taken_nil (hr.kept c hwf).sorted]
    exact (hr.kept c hwf).legal
  · exact accepts hp (hr.kept c hwf) hh g ev hs

end Chart
end ScxmlCore
