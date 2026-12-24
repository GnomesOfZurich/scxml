import ScxmlCore.LegalGraph

/-!
# The exact condition

`Chart.HistorySeparated` reads the lists a chart writes and refuses some
charts no run of which goes wrong. `Chart.runsLegal` follows the runs
instead: it searches the pairs of configuration and record that microsteps
reach, with the records each run has left behind, and answers whether every
configuration among them is legal. On a well-formed chart it answers exactly
that (`Chart.runsLegal_iff`): it refuses a chart only if some run reaches an
illegal configuration.

Unlike `Chart.graph`, whose moves take one transition alone, the search takes
whole microsteps as the selection gives them, so a transition that is never
selected leads nowhere. Three things make it finite and exact:

- a selection depends on the event and the guards only by which transitions
  take the event and hold, so the finitely many `Chart.choices` give every
  selection there is (`Chart.exists_choice`);
- the pairs lie in a finite list (`Chart.pairs`), and `Chart.pairBound`, one
  more than its length, is a bound the search cannot meet;
- the search goes no further from an illegal configuration.

`Chart.runsApart` asks more of the same search: that the states each microstep
enters are apart, so that the order of its targets decides nothing
(`Chart.runsApart_iff`).

The bound is a number to prove with, not a cost: the search ends when it has
followed every pair it finds. That can still be exponentially many in the
size of the chart. `ScxmlCore/Examples.lean` ("No simple condition is exact")
builds charts that show why a condition that is exact has to do such work.
-/

namespace ScxmlCore

/-- Every list that keeps some elements of `l`, in their order. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

theorem mem_subsets {α : Type} {l s : List α} : s ∈ subsets l ↔ s.Sublist l := by
  induction l generalizing s with
  | nil => simp [subsets]
  | cons a l ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    exact or_congr Iff.rfl ⟨fun ⟨r, h, e⟩ => ⟨r, e.symm, h⟩, fun ⟨r, e, h⟩ => ⟨r, h, e.symm⟩⟩

/-- A list in increasing order of numbers below `n` keeps some of them. -/
theorem sublist_range {n : Nat} {l : List Nat} (hs : l.Pairwise (· < ·)) (hl : ∀ x ∈ l, x < n) :
    l.Sublist (List.range n) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact .slnil
    | cons x _ => exact absurd (hl x (by simp)) (by omega)
  | succ n ih =>
    rw [List.range_succ]
    rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
    · exact List.nil_sublist _
    · rw [List.concat_eq_append] at hs hl ⊢
      obtain ⟨h1, -, h2⟩ := List.pairwise_append.1 hs
      by_cases hx : x = n
      · subst hx
        exact (ih h1 fun y hy => h2 y hy x (by simp)).append (List.Sublist.refl _)
      · refine (ih hs fun y hy => ?_).trans (List.sublist_append_left _ _)
        have hxn := hl x (by simp)
        rcases List.mem_append.1 hy with hy | hy
        · have := h2 y hy x (by simp)
          omega
        · cases List.mem_singleton.1 hy
          omega

namespace Descriptor

theorem pfx_matches {p n : String} : (Descriptor.pfx p).matches n = true ↔
    n = p ∨ p.toList ++ ['.'] <+: n.toList := by
  simp [Descriptor.matches]

/-- A name a prefix of `n` matches is one `n` matches, and of two prefixes of
one name the longer is matched by the shorter. -/
theorem matches_longest {p q n : String} (hq : (Descriptor.pfx q).matches n = true)
    (hl : (Descriptor.pfx p).matches n = true → p.toList.length ≤ q.toList.length) :
    (Descriptor.pfx p).matches q = (Descriptor.pfx p).matches n := by
  rw [Bool.eq_iff_iff]
  have hqn : q.toList <+: n.toList := by
    rcases pfx_matches.1 hq with rfl | h
    · exact List.prefix_refl _
    · exact (List.prefix_append _ _).trans h
  constructor
  · intro h
    rcases pfx_matches.1 h with rfl | h
    · exact hq
    · exact pfx_matches.2 (.inr (h.trans hqn))
  · intro h
    have hlen := hl h
    rcases pfx_matches.1 h with rfl | h
    · exact pfx_matches.2 (.inl (String.toList_injective (hqn.eq_of_length_le hlen)))
    · by_cases he : p.toList.length = q.toList.length
      · have := List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans h) hqn hlen
        exact pfx_matches.2 (.inl (String.toList_injective (this.eq_of_length he)).symm)
      · exact pfx_matches.2 (.inr (List.prefix_of_prefix_length_le h hqn (by simp; omega)))

end Descriptor

namespace Chart

variable (c : Chart)

/-! ## The choices -/

/-- The event names the descriptors write. -/
def names : List String :=
  c.transitions.toList.flatMap fun t => t.descriptors.filterMap fun
    | .any => none
    | .pfx p => some p

/-- An event name only the descriptor `*` matches: longer than every name the
chart writes, and without a `.`. -/
def otherName : String :=
  String.ofList (List.replicate ((c.names.map (·.toList.length)).foldl max 0 + 1) 'x')

/-- Events that stand for all: none, one no name matches, and each name. -/
def events : List (Option String) := none :: some c.otherName :: c.names.eraseDups.map some

/-- The guards that can matter for the event `ev`: those of the transitions
that take it. -/
def guardsOf (ev : Option String) : List String :=
  ((c.transitions.toList.filter (takes ev)).filterMap (·.guard)).eraseDups

/-- Guards and an event that stand for all: each event with each set of the
guards that can matter for it. -/
def choices : List (Guards × Option String) :=
  c.events.flatMap fun ev => (subsets (c.guardsOf ev)).map (·, ev)

theorem mem_names {t : Transition} (ht : t ∈ c.transitions.toList) {p : String}
    (hp : Descriptor.pfx p ∈ t.descriptors) : p ∈ c.names :=
  List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨_, hp, rfl⟩⟩

theorem le_foldl_max {l : List Nat} {x b : Nat} (h : x ∈ l ∨ x ≤ b) : x ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simpa using h
  | cons y l ih =>
    refine ih ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr (Nat.le_max_right _ _)
      · exact .inl h
    · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))

theorem not_matches_otherName {p : String} (hp : p ∈ c.names) :
    (Descriptor.pfx p).matches c.otherName = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hl : c.otherName.toList =
      List.replicate ((c.names.map (·.toList.length)).foldl max 0 + 1) 'x' := by
    simp [otherName]
  rcases Descriptor.pfx_matches.1 h with h | h
  · have := le_foldl_max (b := 0) (.inl (List.mem_map_of_mem (f := (·.toList.length)) hp))
    rw [← h, hl, List.length_replicate] at this
    omega
  · have : '.' ∈ c.otherName.toList := h.subset (by simp)
    rw [hl] at this
    exact absurd (List.eq_of_mem_replicate this) (by decide)

/-- Of a list with an element, one with the greatest measure. -/
theorem exists_longest {α : Type} (f : α → Nat) : ∀ {l : List α}, l ≠ [] →
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x
  | [x], _ => ⟨x, by simp, by simp⟩
  | x :: y :: l, _ => by
    obtain ⟨z, hz, h⟩ := exists_longest f (List.cons_ne_nil y l)
    by_cases hx : f x ≤ f z
    · exact ⟨z, List.mem_cons_of_mem _ hz, fun w hw => (List.mem_cons.1 hw).elim (· ▸ hx) (h w)⟩
    · exact ⟨x, by simp, fun w hw => (List.mem_cons.1 hw).elim (· ▸ Nat.le_refl _)
        fun hw => Nat.le_trans (h w hw) (by omega)⟩

/-- **A few events stand for all**: the transitions of the chart take one of
`Chart.events` as they take `ev`, and it is no event only if `ev` is none. -/
theorem exists_event (ev : Option String) : ∃ ev' ∈ c.events, ev'.isNone = ev.isNone ∧
    ∀ t ∈ c.transitions.toList, takes ev' t = takes ev t := by
  cases ev with
  | none => exact ⟨none, by simp [events], rfl, fun _ _ => rfl⟩
  | some n =>
    suffices ∃ n', some n' ∈ c.events ∧
        ∀ p ∈ c.names, (Descriptor.pfx p).matches n' = (Descriptor.pfx p).matches n by
      obtain ⟨n', h1, h2⟩ := this
      refine ⟨_, h1, rfl, fun t ht => ?_⟩
      have h : ∀ d ∈ t.descriptors, d.matches n' = d.matches n := by
        intro d hd
        cases d with
        | any => rfl
        | pfx p => exact h2 p (c.mem_names ht hd)
      rw [Bool.eq_iff_iff]
      simp only [takes, List.any_eq_true]
      exact exists_congr fun d => and_congr_right fun hd => by rw [h d hd]
    by_cases hM : c.names.filter (fun p => (Descriptor.pfx p).matches n) = []
    · refine ⟨c.otherName, by simp [events], fun p hp => ?_⟩
      rw [c.not_matches_otherName hp]
      exact (Bool.eq_false_iff.2 (List.filter_eq_nil_iff.1 hM p hp)).symm
    · obtain ⟨q, hq, h⟩ := exists_longest (fun p : String => p.toList.length) hM
      obtain ⟨hq, hqn⟩ := List.mem_filter.1 hq
      exact ⟨q, by simp [events, hq], fun p hp => Descriptor.matches_longest hqn fun hpn =>
        h p (List.mem_filter.2 ⟨hp, hpn⟩)⟩

/-- **A few choices stand for all**: one of `Chart.choices` selects, in every
configuration and with every record, what the guards `g` and the event `ev`
select. -/
theorem exists_choice (g : Guards) (ev : Option String) :
    ∃ x ∈ c.choices, ∀ cfg r, c.select x.1 cfg r x.2 = c.select g cfg r ev := by
  obtain ⟨ev', hev, hn, h⟩ := c.exists_event ev
  refine ⟨((c.guardsOf ev').filter (g.contains ·), ev'), List.mem_flatMap.2 ⟨ev', hev,
    List.mem_map.2 ⟨_, mem_subsets.2 List.filter_sublist, rfl⟩⟩, fun cfg r => ?_⟩
  have same : ∀ t, (takes ev' (c.tr t) && holds ((c.guardsOf ev').filter (g.contains ·)) (c.tr t)) =
      (takes ev (c.tr t) && holds g (c.tr t)) := by
    intro t
    by_cases ht : t < c.transitions.size
    · have hm : c.tr t ∈ c.transitions.toList := by
        simp [tr, Array.getD_eq_getD_getElem?, ht]
      rw [h _ hm]
      cases hk : takes ev (c.tr t)
      · rfl
      · simp only [Bool.true_and]
        unfold holds
        split
        · rfl
        · rename_i n hg
          have : n ∈ c.guardsOf ev' := List.mem_eraseDups.2
            (List.mem_filterMap.2 ⟨_, List.mem_filter.2 ⟨hm, (h _ hm).trans hk⟩, hg⟩)
          simp [this]
    · have e : c.tr t = default := by simp [tr, Array.getD_eq_getD_getElem?, ht]
      rw [e]
      cases ev <;> cases ev' <;> first | rfl | cases hn
  simp only [select, enabled, firstEnabled, same]

/-! ## The search -/

/-- The microsteps from a legal pair that has not halted, one for each choice
that selects a transition, under the choice's number. -/
def runMoves (p : Pair) : List (Nat × Pair) :=
  if c.halted p.config || !c.legal p.config then []
  else c.choices.zipIdx.filterMap fun (x, i) =>
    let ts := c.select x.1 p.config p.history x.2
    if ts.isEmpty then none else some (i, c.taken p ts)

/-- The pairs the runs reach, up to the first illegal configuration of each,
at most `bound` of them. An edge is a microstep, labelled by the number of
the choice that takes it. -/
def runGraph (bound : Nat) : Graph :=
  searchFrom c.runMoves bound (max bound 1 + 1) 0 { nodes := [c.firstEntry.pair] }

/-- Every record with keys among `hs` that holds lists of states in document
order. -/
def records : List Nat → List Record
  | [] => [[]]
  | h :: hs => records hs ++
      (subsets (List.range c.size)).flatMap fun v => (records hs).map ((h, v) :: ·)

/-- Every pair of a set of states and such a record. -/
def pairs : List Pair :=
  (subsets (List.range c.size)).flatMap fun cfg =>
    (c.records (List.range c.size)).map fun r => ⟨cfg, r⟩

/-- One more than the number of `Chart.pairs`. -/
def pairBound : Nat := 2 ^ c.size * (2 ^ c.size + 1) ^ c.size + 1

/-- **Whether every run stays legal.** -/
def runsLegal : Bool := (c.runGraph c.pairBound).nodes.all fun p => c.legal p.config

/-! ## The bound is never met -/

theorem length_subsets {α : Type} (l : List α) : (subsets l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [subsets, ih, Nat.pow_succ, Nat.mul_two]

theorem length_flatMap_const {α β : Type} (f : α → List β) (n : Nat) (h : ∀ a, (f a).length = n)
    (l : List α) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, h, Nat.succ_mul, Nat.add_comm]

theorem length_records (hs : List Nat) :
    (c.records hs).length = (2 ^ c.size + 1) ^ hs.length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [records, List.length_append, length_flatMap_const _ (c.records hs).length (by simp), ih,
      length_subsets, List.length_range, List.length_cons, Nat.pow_succ, Nat.mul_add, Nat.mul_one,
      Nat.mul_comm, Nat.add_comm]

theorem length_pairs : c.pairs.length + 1 = c.pairBound := by
  rw [pairs, length_flatMap_const _ (c.records (List.range c.size)).length (by simp),
    length_subsets, length_records, List.length_range, pairBound]

/-- What `Chart.pairs` asks: the sets of states of the pair are in document
order and in the chart. -/
structure Sized (p : Pair) : Prop where
  config : p.config.Pairwise (· < ·) ∧ ∀ x ∈ p.config, x < c.size
  keyed : p.history.Keyed
  history : ∀ e ∈ p.history, e.1 < c.size ∧ e.2.Pairwise (· < ·) ∧ ∀ x ∈ e.2, x < c.size

theorem mem_records : ∀ {hs : List Nat} {r : Record}, (r.map (·.1)).Sublist hs →
    (∀ e ∈ r, e.2.Sublist (List.range c.size)) → r ∈ c.records hs
  | [], r, h, _ => by simpa [records] using h
  | k :: hs, r, h, hv => by
    rw [records, List.mem_append]
    rcases List.sublist_cons_iff.1 h with h | ⟨r', e, h⟩
    · exact .inl (mem_records h hv)
    · cases r with
      | nil => cases e
      | cons a r =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact .inr (List.mem_flatMap.2 ⟨a.2, mem_subsets.2 (hv a (by simp)), List.mem_map.2
          ⟨r, mem_records h fun e he => hv e (List.mem_cons_of_mem _ he), rfl⟩⟩)

theorem Sized.mem_pairs {p : Pair} (h : c.Sized p) : p ∈ c.pairs := by
  refine List.mem_flatMap.2 ⟨p.config, mem_subsets.2 (sublist_range h.config.1 h.config.2),
    List.mem_map.2 ⟨p.history, c.mem_records (sublist_range (List.pairwise_map.2 h.keyed) ?_)
      fun e he => sublist_range (h.history e he).2.1 (h.history e he).2.2, rfl⟩⟩
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact (h.history e he).1

/-- What the exits record is in document order. -/
theorem recordExits_sized (hwf : c.WF) {cfg : List Nat} (hs : cfg.Pairwise (· < ·)) (order : List Nat)
    {r : Record} (hr : ∀ e ∈ r, e.1 < c.size ∧ e.2.Pairwise (· < ·)) :
    ∀ e ∈ c.recordExits cfg r order, e.1 < c.size ∧ e.2.Pairwise (· < ·) := by
  refine foldl_inv (fun r : Record => ∀ e ∈ r, e.1 < c.size ∧ e.2.Pairwise (· < ·)) hr
    fun r s _ hr => foldl_inv (fun r : Record => ∀ e ∈ r, e.1 < c.size ∧ e.2.Pairwise (· < ·)) hr
      fun r h hh hr e he => ?_
  rcases Record.mem_set r he with rfl | he
  · refine ⟨?_, ?_⟩
    · have hm := (List.mem_filter.1 hh).1
      by_cases hs : s < c.size
      · exact (c.child_facts hwf hs hm).2.1
      · have e : c.st s = default := by simp [st, Array.getD_eq_getD_getElem?, show ¬s < c.states.size from hs]
        rw [e] at hm
        cases hm
    · show (c.recordOf cfg s h).Pairwise (· < ·)
      unfold recordOf
      split <;> exact hs.filter _
  · exact hr e he

/-- What the search knows of a node: a run reaches it, `Chart.pairs` holds
it, and it is kept when it is legal. -/
structure Found (p : Pair) : Prop where
  reaches : c.Reaches p
  sized : c.Sized p
  kept : c.Legal p.config → c.Kept p

theorem sized_of_reaches (hwf : c.WF) {p : Pair} (h : c.Reaches p)
    (hs : p.config.Pairwise (· < ·)) (hk : p.history.Keyed)
    (hh : ∀ e ∈ p.history, e.1 < c.size ∧ e.2.Pairwise (· < ·)) : c.Sized p :=
  have h := c.reaches_ok hwf h
  ⟨⟨hs, fun x hx => (h.1 x hx).lt_size c hwf⟩, hk, fun e he => ⟨(hh e he).1, (hh e he).2,
    fun x hx => (h.2 e he x hx).lt_size c hwf⟩⟩

theorem found_first (hwf : c.WF) : c.Found c.firstEntry.pair := by
  obtain ⟨-, f2, f3⟩ := c.enterStates_config { config := [], history := [] }
    (c.entrySet [] [({ source := 0, targets := c.initial }, .root)])
  have e : c.firstEntry.pair.history = [] := f3
  refine ⟨.first, c.sized_of_reaches hwf .first (f2 List.Pairwise.nil) ?_ ?_, c.firstEntry_kept⟩ <;>
    rw [e]
  · exact List.Pairwise.nil
  · simp

/-- A microstep from a legal pair found ends in one found. -/
theorem Found.micro (hwf : c.WF) {p : Pair} (hp : c.Found p) (hl : c.Legal p.config)
    (hh : c.halted p.config = false) (g : Guards) (ev : Option String)
    (hs : c.select g p.config p.history ev ≠ []) :
    c.Found (c.taken p (c.select g p.config p.history ev)) := by
  have hr := Reaches.micro g ev hp.reaches hh hs
  have hsrc := fun i (hi : i ∈ c.select g p.config p.history ev) => c.select_source hwf hl hi
  have hf := c.select_conflictFree g p.config p.history ev
  obtain ⟨h1, -, -, h4⟩ := (hp.kept hl).stored c hwf hsrc hf
  refine ⟨hr, c.sized_of_reaches hwf hr h1 h4 ?_, (hp.kept hl).taken_of_legal c hwf hsrc hf⟩
  show ∀ e ∈ (c.microstepCore (Run.ofPair p) ev _).history, _
  rw [(c.microstepCore_facts _ _ _).1,
    (c.exitStates_config (Run.ofPair p) _ (hp.sized.config.1.imp Nat.ne_of_lt)).2.2]
  exact c.recordExits_sized hwf hp.sized.config.1 _
    fun e he => ⟨(hp.sized.history e he).1, (hp.sized.history e he).2.1⟩

theorem mem_runMoves {p q : Pair} {i : Nat} (h : (i, q) ∈ c.runMoves p) :
    c.halted p.config = false ∧ c.Legal p.config ∧ ∃ x, c.choices[i]? = some x ∧
      c.select x.1 p.config p.history x.2 ≠ [] ∧
      q = c.taken p (c.select x.1 p.config p.history x.2) := by
  unfold runMoves at h
  split at h
  · cases h
  · rename_i hc
    obtain ⟨⟨x, j⟩, hx, h⟩ := List.mem_filterMap.1 h
    dsimp only at h
    split at h
    · cases h
    · rename_i hs
      cases h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
        Bool.not_eq_false] at hc
      exact ⟨hc.1, (c.legal_iff _).1 hc.2, x, List.mem_zipIdx_iff_getElem?.1 hx,
        by simpa using hs, rfl⟩

theorem runMoves_of_select {p : Pair} (hl : c.Legal p.config) (hh : c.halted p.config = false)
    (g : Guards) (ev : Option String) (hs : c.select g p.config p.history ev ≠ []) :
    ∃ i, (i, c.taken p (c.select g p.config p.history ev)) ∈ c.runMoves p := by
  obtain ⟨x, hx, h⟩ := c.exists_choice g ev
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  rw [← h] at hs ⊢
  refine ⟨i, ?_⟩
  rw [runMoves, ite_eq_right (by simp [hh, (c.legal_iff _).2 hl])]
  exact List.mem_filterMap.2 ⟨(x, i), List.mem_zipIdx_iff_getElem?.2 hi, by simp [hs]⟩

/-- Every node is found by a run, and every edge is a microstep of the choice
it is labelled by, whatever the bound. -/
theorem runGraph_sound (hwf : c.WF) (bound : Nat) :
    (∀ e ∈ (c.runGraph bound).edges, ∃ p q, (c.runGraph bound).nodes[e.source]? = some p ∧
      (c.runGraph bound).nodes[e.target]? = some q ∧ (e.transition, q) ∈ c.runMoves p) ∧
    ∀ p ∈ (c.runGraph bound).nodes, c.Found p :=
  searchFrom_sound c.runMoves c.Found (fun _ _ _ hp hm => by
    obtain ⟨hh, hl, x, -, hs, rfl⟩ := c.mem_runMoves hm
    exact hp.micro c hwf hl hh _ _ hs) (c.found_first hwf) bound _

/-- The search lists no pair twice. -/
theorem searchFrom_nodup {mv : Pair → List (Nat × Pair)} {bound fuel : Nat} {p0 : Pair} :
    (searchFrom mv bound fuel 0 { nodes := [p0] }).nodes.Nodup := by
  refine searchFrom_inv (P := fun g => g.nodes.Nodup) (fun g i p m _ _ h => ?_) (fun _ h => h) _ 0 _
    (by simp)
  unfold addMove
  split
  · exact h
  split
  · exact h
  · rename_i hn
    split
    · exact h
    · refine List.nodup_append.2 ⟨h, by simp, fun a ha b hb e => ?_⟩
      cases List.mem_singleton.1 hb
      have hn : ∀ x ∈ g.nodes, ¬x = m.2 := by simpa [List.idxOf?] using hn
      exact hn a ha e

/-- **The search ends**: the bound `Chart.pairBound` never stops it. -/
theorem runGraph_complete (hwf : c.WF) : (c.runGraph c.pairBound).complete = true := by
  refine Bool.of_not_eq_false fun h => ?_
  have h1 := searchFrom_bound c.runMoves c.pairBound _ 0 _
    (by simp only [List.length_singleton]; omega) rfl (Nat.zero_le _) (by omega) h
  have h2 := (searchFrom_nodup (mv := c.runMoves)).length_le_of_subset
    fun p hp => ((c.runGraph_sound hwf c.pairBound).2 p hp).sized.mem_pairs c
  have := c.length_pairs
  omega

/-! ## The answer -/

/-- While the search finds no illegal configuration, it finds every pair a
run reaches. -/
theorem runGraph_reaches {bound : Nat} (h : (c.runGraph bound).complete = true)
    (hl : ∀ q ∈ (c.runGraph bound).nodes, c.Legal q.config) {p : Pair} (hp : c.Reaches p) :
    ∃ i : Nat, (c.runGraph bound).nodes[i]? = some p := by
  induction hp with
  | first => exact ⟨0, (searchFrom_facts c.runMoves bound _ 0 _).1.1 0 _ rfl⟩
  | micro g ev _ hh hs ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨k, hk⟩ := c.runMoves_of_select (hl _ (List.mem_of_getElem? hi)) hh g ev hs
    obtain ⟨j, hj, -⟩ := (searchFrom_facts c.runMoves bound _ 0 _).2 h i _ (Nat.zero_le i) hi _ hk
    exact ⟨j, hj⟩

/-- A complete search answers for every run, under any bound. -/
theorem reaches_legal_iff_of_complete (hwf : c.WF) {bound : Nat}
    (h : (c.runGraph bound).complete = true) :
    (∀ p, c.Reaches p → c.Legal p.config) ↔ ∀ p ∈ (c.runGraph bound).nodes, c.Legal p.config :=
  ⟨fun hr p hp => hr p ((c.runGraph_sound hwf bound).2 p hp).reaches, fun hl _ hp =>
    let ⟨_, hi⟩ := c.runGraph_reaches h hl hp
    hl _ (List.mem_of_getElem? hi)⟩

/-- **The condition is exact.** On a well-formed chart `Chart.runsLegal`
holds if and only if every configuration a run reaches is legal, so it
refuses a chart only when some run reaches an illegal configuration. -/
theorem runsLegal_iff (hwf : c.WF) :
    c.runsLegal = true ↔ ∀ p, c.Reaches p → c.Legal p.config := by
  rw [c.reaches_legal_iff_of_complete hwf (c.runGraph_complete hwf)]
  simp only [runsLegal, List.all_eq_true, c.legal_iff]

/-- A chart it refuses has a run that ends in an illegal configuration. -/
theorem exists_illegal (hwf : c.WF) (h : c.runsLegal = false) :
    ∃ p, c.Reaches p ∧ ¬ c.Legal p.config := by
  obtain ⟨p, hp, hl⟩ := List.all_eq_false.1 h
  exact ⟨p, ((c.runGraph_sound hwf _).2 p hp).reaches, fun h => hl ((c.legal_iff _).2 h)⟩

/-- It admits every chart `Chart.HistorySeparated` admits. -/
theorem HistorySeparated.runsLegal (hwf : c.WF) (hsep : c.HistorySeparated) :
    c.runsLegal = true :=
  (c.runsLegal_iff hwf).2 fun _ => c.reaches_legal hwf hsep

/-! ## What the runs enter -/

/-- `RowsApart` as a `Bool`. -/
def rowsApart (p : Pair) (ts : List Nat) : Bool := ts.all fun i =>
  c.allApart (c.effTargets (c.afterExits p ts) (c.tr i).targets)
    (c.effTargets (c.afterExits p ts) (c.tr i).targets)

theorem rowsApart_iff {p : Pair} {ts : List Nat} : c.rowsApart p ts = true ↔ c.RowsApart p ts := by
  simp only [rowsApart, List.all_eq_true, allApart_iff, RowsApart, Compatible]

/-- Whether the configuration of each node of `g` is legal, and what each
microstep from it enters is apart. -/
def apartFrom (g : Graph) : Bool := g.nodes.all fun p => c.legal p.config &&
  (c.halted p.config || c.choices.all fun x => c.rowsApart p (c.select x.1 p.config p.history x.2))

/-- Whether what each microstep of a run enters is apart: `Chart.MeetsApart`,
on a chart whose entries by default are. -/
def runsApart : Bool := c.apartFrom (c.runGraph c.pairBound)

/-- A search that ends decides it, whatever its bound. -/
theorem meetsApart_iff_of_complete (hwf : c.WF) (hent : c.EntrySeparated) {bound : Nat}
    (hc : (c.runGraph bound).complete = true) :
    c.apartFrom (c.runGraph bound) = true ↔ c.MeetsApart := by
  simp only [apartFrom, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, rowsApart_iff,
    c.legal_iff]
  constructor
  · intro h p hp hh g ev
    obtain ⟨i, hi⟩ := c.runGraph_reaches hc (fun q hq => (h q hq).1) hp
    obtain ⟨x, hx, e⟩ := c.exists_choice g ev
    exact e _ _ ▸ (h p (List.mem_of_getElem? hi)).2.resolve_left (by simp [hh]) x hx
  · intro h p hp
    have hp := ((c.runGraph_sound hwf bound).2 p hp).reaches
    refine ⟨(h.reaches_good c hwf hent hp).1, ?_⟩
    cases hh : c.halted p.config
    · exact .inr fun x _ => h p hp hh _ _
    · exact .inl rfl

theorem runsApart_iff (hwf : c.WF) (hent : c.EntrySeparated) :
    c.runsApart = true ↔ c.MeetsApart :=
  c.meetsApart_iff_of_complete hwf hent (c.runGraph_complete hwf)

end Chart
end ScxmlCore
