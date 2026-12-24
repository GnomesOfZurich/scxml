import ScxmlCore.Inside

/-!
# Charts joined as the regions of one parallel state

`Chart.compose` places charts side by side, as the crate's `compose` does: a
top-level parallel state with one compound region per part, each holding the
part's top-level states and entering the part's initial list. Position 0 is
the parallel state, and each region is followed by the states of its part,
so that the joined chart is in document order.

`Chart.compose` takes the parts with their ids as they are, and asks that
they be disjoint. The crate's function also renames the states of a part;
`Chart.prefixed` is that step, and `Chart.composeNamed` both together, which
the oracle compares with the crate's. `README.md` says where they could
differ.

`Chart.Part J c q m` says that `J` holds the chart `c` below the region `q`,
its transitions from position `m` on, and all that is proved of a part rests
on it. `Chart.compose_part` gives it for each part of a joined chart, and
`Chart.compose_wf` proves the joined chart well formed when the parts are.
-/

namespace ScxmlCore

/-- The state `s` of a part moved below the region `q`: positions of states
moved by `q + 1`, those of transitions by `m`, a top-level state below `q`. -/
def State.moved (q m : Nat) (s : State) : State :=
  { s with
    parent := some (match s.parent with
      | some p => p + (q + 1)
      | none => q)
    children := s.children.map (· + (q + 1))
    initial := s.initial.map (· + (q + 1))
    transitions := s.transitions.map (· + m)
    historyDefault := s.historyDefault.map (HistoryDefault.moved (q + 1)) }

/-- The transition `t` of a part moved below the region `q`. -/
def Transition.moved (q : Nat) (t : Transition) : Transition :=
  { t with source := t.source + (q + 1), targets := t.targets.map (· + (q + 1)) }

namespace Chart

/-- The region at position `q` that holds the chart `c`. -/
def region (name : String) (c : Chart) (q : Nat) : State :=
  { id := name, kind := .compound, parent := some 0,
    children := c.topLevel.map (· + (q + 1)), initial := c.initial.map (· + (q + 1)) }

/-- The regions and their states, the first region at `q` and the first
transition at `m`. -/
def joinStates : Nat → Nat → List (String × Chart) → List State
  | _, _, [] => []
  | q, m, (name, c) :: rest =>
    region name c q :: c.states.toList.map (State.moved q m) ++
      joinStates (q + 1 + c.size) (m + c.tsize) rest

def joinTransitions : Nat → List (String × Chart) → List Transition
  | _, [] => []
  | q, (_, c) :: rest =>
    c.transitions.toList.map (Transition.moved q) ++ joinTransitions (q + 1 + c.size) rest

/-- The positions of the regions, the first at `q`. -/
def joinRegions : Nat → List (String × Chart) → List Nat
  | _, [] => []
  | q, (_, c) :: rest => q :: joinRegions (q + 1 + c.size) rest

/-- The charts of `parts`, each with the name of its region, joined as the
regions of one parallel state `id`. -/
def compose (id : String) (parts : List (String × Chart)) : Chart :=
  { initial := [0]
    states := ({ id, kind := .parallel, children := joinRegions 1 parts } ::
      joinStates 1 0 parts).toArray
    transitions := (joinTransitions 1 parts).toArray }

/-- The descriptor of a transition of the part `name`: one that names the
done event of a state of the part, whose ids are `own`, names it by its new
id. -/
def renamed (own : List String) (name : String) : Descriptor → Descriptor
  | .any => .any
  | .pfx p =>
    if own.any (fun id => p.startsWith "done.state." && (Descriptor.pfx p).matches
      ("done.state." ++ id)) then .pfx (s!"done.state.{name}." ++ (p.drop 11).toString)
    else .pfx p

/-- The chart with the name of its part before each state's id. -/
def prefixed (name : String) (c : Chart) : Chart :=
  let own := c.states.toList.map (·.id)
  { c with
    states := c.states.map fun s => { s with id := s!"{name}.{s.id}" }
    transitions := c.transitions.map fun t =>
      { t with descriptors := t.descriptors.map (renamed own name) } }

/-- `compose` as the crate's function has it: the ids of each part carry its
name. -/
def composeNamed (id : String) (parts : List (String × Chart)) : Chart :=
  compose id (parts.map fun (name, c) => (name, c.prefixed name))

/-- The number of states the regions of `parts` take. -/
def width : List (String × Chart) → Nat
  | [] => 0
  | (_, c) :: rest => 1 + c.size + width rest

/-- The number of transitions of `parts`. -/
def twidth : List (String × Chart) → Nat
  | [] => 0
  | (_, c) :: rest => c.tsize + twidth rest

/-- The chart `J` holds the chart `c` below the region `q`, its transitions
from position `m` on, the region being a child of the parallel state 0. -/
structure Part (J c : Chart) (q m : Nat) : Prop where
  pos : 0 < q
  size : q + 1 + c.size ≤ J.size
  tsize : m + c.tsize ≤ J.tsize
  st : ∀ s, s < c.size → J.st (s + (q + 1)) = (c.st s).moved q m
  tr : ∀ t, t < c.tsize → J.tr (t + m) = (c.tr t).moved q
  region : ∃ name, J.st q = region name c q
  root : J.kind 0 = .parallel ∧ J.parent 0 = none ∧ (J.st 0).transitions = []

/-! ## The parts of a joined chart -/

theorem joinStates_length : ∀ (parts : List (String × Chart)) (q m : Nat),
    (joinStates q m parts).length = width parts
  | [], _, _ => rfl
  | (_, c) :: rest, q, m => by
    simp only [joinStates, width, List.length_append, List.length_cons, List.length_map,
      Array.length_toList, joinStates_length rest, Chart.size]
    omega

theorem joinTransitions_length : ∀ (parts : List (String × Chart)) (q : Nat),
    (joinTransitions q parts).length = twidth parts
  | [], _ => rfl
  | (_, c) :: rest, q => by
    simp [joinTransitions, twidth, joinTransitions_length rest, Chart.tsize]

theorem joinStates_append (post : List (String × Chart)) :
    ∀ (pre : List (String × Chart)) (q m : Nat), joinStates q m (pre ++ post) =
      joinStates q m pre ++ joinStates (q + width pre) (m + twidth pre) post
  | [], _, _ => by simp [joinStates, width, twidth]
  | (_, c) :: rest, q, m => by
    simp only [List.cons_append, joinStates, width, twidth, joinStates_append post rest,
      List.append_assoc, Nat.add_assoc]

theorem joinTransitions_append (post : List (String × Chart)) :
    ∀ (pre : List (String × Chart)) (q : Nat), joinTransitions q (pre ++ post) =
      joinTransitions q pre ++ joinTransitions (q + width pre) post
  | [], _ => by simp [joinTransitions, width]
  | (_, c) :: rest, q => by
    simp only [List.cons_append, joinTransitions, width, joinTransitions_append post rest,
      List.append_assoc, Nat.add_assoc]

variable {id : String} {parts : List (String × Chart)}

theorem compose_size : (compose id parts).size = 1 + width parts := by
  simp only [compose, Chart.size, List.size_toArray, List.length_cons, joinStates_length]
  omega

theorem compose_tsize : (compose id parts).tsize = twidth parts := by
  simp [compose, Chart.tsize, joinTransitions_length]

theorem compose_st_succ (s : Nat) :
    (compose id parts).st (s + 1) = (joinStates 1 0 parts).getD s default := by
  simp [compose, st]

theorem compose_st_zero : (compose id parts).st 0 =
    { id, kind := .parallel, children := joinRegions 1 parts } := by
  simp [compose, st]

theorem compose_part {pre post : List (String × Chart)} {name : String} {c : Chart}
    (h : parts = pre ++ (name, c) :: post) :
    Part (compose id parts) c (1 + width pre) (twidth pre) ∧
      (compose id parts).st (1 + width pre) = region name c (1 + width pre) := by
  have hst : joinStates 1 0 parts = joinStates 1 0 pre ++
      (region name c (1 + width pre) ::
        c.states.toList.map (State.moved (1 + width pre) (twidth pre)) ++
        joinStates (1 + width pre + 1 + c.size) (twidth pre + c.tsize) post) := by
    rw [h, joinStates_append, joinStates, Nat.zero_add]
  have hw : ∀ (pre : List (String × Chart)), width (pre ++ (name, c) :: post) =
      width pre + (1 + c.size + width post) := by
    intro pre
    induction pre with
    | nil => simp [width]
    | cons a rest ih => simp only [List.cons_append, width, ih]; omega
  have htw : ∀ (pre : List (String × Chart)), twidth (pre ++ (name, c) :: post) =
      twidth pre + (c.tsize + twidth post) := by
    intro pre
    induction pre with
    | nil => simp [twidth]
    | cons a rest ih => simp only [List.cons_append, twidth, ih]; omega
  have hreg : (compose id parts).st (1 + width pre) = region name c (1 + width pre) := by
    rw [Nat.add_comm 1, compose_st_succ, hst, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [joinStates_length])]
    simp only [joinStates_length, Nat.add_comm (width pre) 1, Nat.sub_self, List.cons_append,
      List.getElem?_cons_zero, Option.getD_some]
  refine ⟨⟨by omega, ?_, ?_, fun s hs => ?_, fun t ht => ?_, ⟨name, hreg⟩, ?_⟩, hreg⟩
  · rw [compose_size, h, hw]
    omega
  · rw [compose_tsize, h, htw]
    omega
  · rw [show s + (1 + width pre + 1) = (width pre + (s + 1)) + 1 by omega, compose_st_succ, hst,
      ← joinStates_length pre 1 0, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_append_left (by simpa [Chart.size] using hs),
      List.getElem?_map]
    have hs' : s < c.states.size := hs
    simp [st, hs', joinStates_length]
  · have htr : joinTransitions 1 parts = joinTransitions 1 pre ++
        (c.transitions.toList.map (Transition.moved (1 + width pre)) ++
          joinTransitions (1 + width pre + 1 + c.size) post) := by
      rw [h, joinTransitions_append, joinTransitions]
    have ht' : t < c.transitions.size := ht
    simp only [tr, compose, htr, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    rw [Nat.add_comm t, ← joinTransitions_length pre 1,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using ht')]
    simp [ht']
  · simp [kind, parent, compose_st_zero]

theorem width_split : ∀ (parts : List (String × Chart)) (s : Nat), s < width parts →
    ∃ pre name c post, parts = pre ++ (name, c) :: post ∧
      width pre ≤ s ∧ s < width pre + 1 + c.size
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | (name, c) :: rest, s, h => by
    by_cases hs : s < 1 + c.size
    · exact ⟨[], name, c, rest, rfl, Nat.zero_le _, by simpa [width] using hs⟩
    · simp only [width] at h
      obtain ⟨pre, name', c', post, he, h1, h2⟩ := width_split rest (s - (1 + c.size)) (by omega)
      refine ⟨(name, c) :: pre, name', c', post, by rw [he]; rfl, ?_, ?_⟩ <;>
        simp only [width] <;> omega

theorem twidth_split : ∀ (parts : List (String × Chart)) (t : Nat), t < twidth parts →
    ∃ pre name c post, parts = pre ++ (name, c) :: post ∧
      twidth pre ≤ t ∧ t < twidth pre + c.tsize
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | (name, c) :: rest, t, h => by
    by_cases ht : t < c.tsize
    · exact ⟨[], name, c, rest, rfl, Nat.zero_le _, by simpa [twidth] using ht⟩
    · simp only [twidth] at h
      obtain ⟨pre, name', c', post, he, h1, h2⟩ := twidth_split rest (t - c.tsize) (by omega)
      refine ⟨(name, c) :: pre, name', c', post, by rw [he]; rfl, ?_, ?_⟩ <;>
        simp only [twidth] <;> omega

theorem mem_joinRegions {x : Nat} : ∀ (parts : List (String × Chart)) (q : Nat),
    x ∈ joinRegions q parts ↔ ∃ pre name c post, parts = pre ++ (name, c) :: post ∧
      x = q + width pre
  | [], q => by simp [joinRegions]
  | (name, c) :: rest, q => by
    rw [joinRegions, List.mem_cons, mem_joinRegions rest]
    constructor
    · rintro (rfl | ⟨pre, name', c', post, he, rfl⟩)
      · exact ⟨[], name, c, rest, rfl, rfl⟩
      · exact ⟨(name, c) :: pre, name', c', post, by rw [he]; rfl, by simp only [width]; omega⟩
    · rintro ⟨pre, name', c', post, he, rfl⟩
      cases pre with
      | nil => exact Or.inl rfl
      | cons a pre =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        exact Or.inr ⟨pre, name', c', post, he, by simp only [width]; omega⟩

theorem joinRegions_pairwise : ∀ (parts : List (String × Chart)) (q : Nat),
    (joinRegions q parts).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | (name, c) :: rest, q => by
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, joinRegions_pairwise rest _⟩
    obtain ⟨pre, _, _, _, -, rfl⟩ := (mem_joinRegions rest _).1 hx
    omega

/-- Every state of a joined chart is the parallel state, a region, or a state
of a part. -/
theorem compose_cover {s : Nat} (hs : s < (compose id parts).size) :
    s = 0 ∨ ∃ pre name c post, parts = pre ++ (name, c) :: post ∧
      (s = 1 + width pre ∨ ∃ s', s' < c.size ∧ s = s' + (1 + width pre + 1)) := by
  rw [compose_size] at hs
  by_cases h0 : s = 0
  · exact Or.inl h0
  · obtain ⟨pre, name, c, post, he, h1, h2⟩ := width_split parts (s - 1) (by omega)
    refine Or.inr ⟨pre, name, c, post, he, ?_⟩
    by_cases h : s = 1 + width pre
    · exact Or.inl h
    · exact Or.inr ⟨s - (1 + width pre + 1), by omega, by omega⟩

/-- Every transition of a joined chart is one of a part. -/
theorem compose_tcover {t : Nat} (ht : t < (compose id parts).tsize) :
    ∃ pre name c post, parts = pre ++ (name, c) :: post ∧
      ∃ t', t' < c.tsize ∧ t = t' + twidth pre := by
  rw [compose_tsize] at ht
  obtain ⟨pre, name, c, post, he, h1, h2⟩ := twidth_split parts t ht
  exact ⟨pre, name, c, post, he, t - twidth pre, by omega, by omega⟩

/-! ## A part sits in the chart -/

namespace Part

variable {J c : Chart} {q m : Nat}

theorem parent_eq (P : Part J c q m) {s : Nat} (hs : s < c.size) :
    J.parent (s + (q + 1)) = some (match c.parent s with
      | some p => p + (q + 1)
      | none => q) := by
  simp only [parent, P.st s hs, State.moved]

theorem region_kind (P : Part J c q m) : J.kind q = .compound := by
  obtain ⟨name, h⟩ := P.region
  simp only [kind, h, Chart.region]

theorem region_parent (P : Part J c q m) : J.parent q = some 0 := by
  obtain ⟨name, h⟩ := P.region
  simp only [parent, h, Chart.region]

theorem region_ancestors (P : Part J c q m) : J.ancestors q = [0] := by
  rw [J.ancestors_of_parent P.region_parent P.pos,
    J.ancestors_of_not_parent (s := 0) (by simp [P.root.2.1])]

/-- The ancestors of a state of the part: its own, the region and the
parallel state. -/
theorem ancestors_eq (hwf : c.WF) (P : Part J c q m) (s : Nat) (hs : s < c.size) :
    J.ancestors (s + (q + 1)) = (c.ancestors s).map (· + (q + 1)) ++ [q, 0] := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    have hp := P.parent_eq hs
    cases h : c.parent s with
    | none =>
      simp only [h] at hp
      rw [J.ancestors_of_parent hp (by omega), P.region_ancestors,
        c.ancestors_of_not_parent (by simp [h])]
      rfl
    | some p =>
      simp only [h] at hp
      have hlt := (c.parent_facts hwf hs h).1
      rw [J.ancestors_of_parent (p := p + (q + 1)) hp (by omega), ih p hlt (by omega),
        c.ancestors_of_parent h hlt]
      rfl

/-- **Each part sits in the composed chart below its region.** -/
theorem embeds (hwf : c.WF) (P : Part J c q m) :
    Embeds J c (q + 1) c.size (· + m) [q, 0] where
  le := Nat.le_refl _
  size := by have := P.size; omega
  kind s hs := by simp only [kind, P.st s hs, State.moved]
  children s hs := by rw [P.st s hs, State.moved]
  initial s hs := by rw [P.st s hs, State.moved]
  default s hs := by rw [P.st s hs, State.moved]
  transitions s hs := by rw [P.st s hs, State.moved]
  content s hs := by rw [P.st s hs, State.moved]; exact ⟨rfl, rfl, rfl, rfl⟩
  parent s p hs := by
    rw [P.parent_eq hs]
    cases c.parent s with
    | some p' => simp
    | none =>
      simp only [Option.some.injEq, reduceCtorEq, iff_false]
      omega
  parent_lt s p hs hp := Nat.lt_trans (c.parent_lt hwf hp) hs
  ancestors s hs := P.ancestors_eq hwf s hs
  above a ha := by
    have := P.pos
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  child_lt s hs x hx := (c.child_facts hwf hs hx).2.1
  initial_lt s hs x hx := by
    by_cases hc : c.isCompound s = true
    · exact c.lt_size_of_isDescendant ((c.compound_facts hwf hs hc).2 x hx)
    · have hk := c.kindOk_of hwf hs
      unfold kindOk at hk
      cases hkind : (c.st s).kind <;> simp_all [isCompound, kind]
  default_lt s hs ts rs hd x hx := by
    refine c.written_lt hwf hs ?_
    simpa only [writtenTargets, hd] using hx
  tr_lt t ht := by have := P.tsize; omega
  source_lt t ht := by
    have h := hwf.2.2 t ht
    simp only [transitionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  source t ht := by rw [P.tr t ht, Transition.moved]
  label t ht := by rw [P.tr t ht, Transition.moved]; exact ⟨rfl, rfl, rfl⟩
  inj a b _ _ h := by omega

theorem rooted (hwf : c.WF) (P : Part J c q m) : (P.embeds hwf).Rooted :=
  fun _ _ _ _ _ => .inr (.inr (.inr ⟨q, [0], rfl, by simp [isParallel, P.region_kind]⟩))

theorem below_region (hwf : c.WF) (P : Part J c q m) {x : Nat} (hx : x < c.size) :
    J.isDescendant (x + (q + 1)) q = true := by
  rw [J.isDescendant_iff, P.ancestors_eq hwf x hx]
  simp

theorem top_not_history (hwf : c.WF) {x : Nat} (hx : x < c.size) (hp : c.parent x = none) :
    c.isHistory x = false := by
  cases hh : c.isHistory x
  · rfl
  · obtain ⟨p, hp'⟩ := c.hist_parent hwf hx hh
    rw [hp] at hp'
    cases hp'

theorem region_childStates (hwf : c.WF) (P : Part J c q m) :
    J.childStates q = c.topLevel.map (· + (q + 1)) := by
  obtain ⟨name, h⟩ := P.region
  simp only [childStates, h, Chart.region]
  refine List.filter_eq_self.2 fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hyl, hyp⟩ := c.mem_topLevel_iff.1 hy
  rw [(P.embeds hwf).isHistory_eq hyl, top_not_history hwf hyl hyp]
  rfl

/-! ## The checks of a part -/

theorem targetList_moved (hwf : c.WF) (P : Part J c q m) {l : List Nat}
    (h : c.targetList l = true) : J.targetList (l.map (· + (q + 1))) = true := by
  have hsize := P.size
  rw [(P.embeds hwf).targetList_eq (P.rooted hwf) (by omega) fun x hx => c.targetList_lt h hx]
  exact h

theorem treeOk_moved (hwf : c.WF) (P : Part J c q m) {s : Nat} (hs : s < c.size) :
    J.treeOk (s + (q + 1)) = true := by
  have hsize := P.size
  have htsize := P.tsize
  have hpos := P.pos
  have E := P.embeds hwf
  have h := c.treeOk_of hwf hs
  simp only [treeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [P.st s hs, State.moved]
  refine ⟨⟨⟨⟨?_, ?_⟩, by rw [Embeds.increasing_moved]; exact h3⟩, ?_⟩,
    by rw [Embeds.increasing_moved]; exact h5⟩
  · cases hp : (c.st s).parent with
    | none =>
      obtain ⟨name, hreg⟩ := P.region
      have hmem : s ∈ c.topLevel := c.mem_topLevel_iff.2 ⟨hs, hp⟩
      have hprev : s + (q + 1) - 1 = q ∨ J.isDescendant (s + (q + 1) - 1) q = true := by
        by_cases h0 : s = 0
        · exact Or.inl (by omega)
        · refine Or.inr ?_
          rw [show s + (q + 1) - 1 = (s - 1) + (q + 1) by omega]
          exact P.below_region hwf (by omega)
      simp only [isHistory, P.region_kind, hreg, Chart.region, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_false, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
        List.mem_map]
      exact ⟨⟨⟨by omega, trivial⟩, s, hmem, rfl⟩, hprev⟩
    | some p =>
      simp only [hp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
        beq_iff_eq, List.contains_eq_mem] at h1
      obtain ⟨⟨⟨hlt, hnh⟩, hmem⟩, hprev⟩ := h1
      have hpl : p < c.size := by omega
      simp only [E.isHistory_eq hpl, hnh, P.st p hpl, State.moved, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_false, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
        List.mem_map]
      refine ⟨⟨⟨by omega, trivial⟩, s, hmem, rfl⟩, ?_⟩
      rw [show s + (q + 1) - 1 = (s - 1) + (q + 1) by omega,
        E.isDescendant_eq (show s - 1 < c.size by omega)]
      exact hprev.imp_left fun e => by omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨⟨k1, k2⟩, k3⟩ := h2 x hx
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [P.parent_eq k2, k3]
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k1, k2⟩ := h4 t ht
    refine ⟨by omega, ?_⟩
    rw [P.tr t k1, Transition.moved, k2]

theorem kindOk_moved (hwf : c.WF) (P : Part J c q m) {s : Nat} (hs : s < c.size) :
    J.kindOk (s + (q + 1)) = true := by
  have hsize := P.size
  rw [(P.embeds hwf).kindOk_eq (P.rooted hwf) (by omega) hs fun hp =>
    ⟨top_not_history hwf hs hp, fun _ p h => ?_⟩]
  · exact c.kindOk_of hwf hs
  · rw [P.parent_eq hs, hp] at h
    cases h
    simp [isParallel, P.region_kind]

theorem noDefaultCycle_moved (hwf : c.WF) (P : Part J c q m) {s : Nat} (hs : s < c.size) :
    J.noDefaultCycle (s + (q + 1)) = true := by
  have h := (hwf.2.1 s hs).2.2
  have hsize := P.size
  have E := P.embeds hwf
  unfold noDefaultCycle at h ⊢
  rw [E.isHistory_eq hs]
  cases hh : c.isHistory s
  · rfl
  · simp only [hh, Bool.not_true, Bool.false_or] at h ⊢
    have := E.defaultsAcyclic_eq (J.size + 1) [] s hs
    rw [List.map_nil] at this
    rw [this]
    exact c.defaultsAcyclic_mono (by omega) h

theorem transitionOk_moved (hwf : c.WF) (P : Part J c q m) {t : Nat} (ht : t < c.tsize) :
    J.transitionOk (t + m) = true := by
  have h := hwf.2.2 t ht
  have hsize := P.size
  simp only [transitionOk, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h ⊢
  simp only [P.tr t ht, Transition.moved, P.st _ h.1.1, State.moved]
  exact ⟨⟨by omega, List.mem_map.2 ⟨t, h.1.2, rfl⟩⟩, P.targetList_moved hwf h.2⟩

end Part

/-! ## The composed chart is well formed -/

theorem increasing_of_pairwise : ∀ {l : List Nat}, l.Pairwise (· < ·) → increasing l = true
  | [], _ => by simp [increasing]
  | [_], _ => by simp [increasing]
  | a :: b :: l, h => by
    rw [List.pairwise_cons] at h
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1 b (by simp), increasing_of_pairwise h.2⟩

/-- The ids a joined chart holds: the parallel state's, and each region's
with those of its part. -/
def composeIds (id : String) (parts : List (String × Chart)) : List String :=
  id :: parts.flatMap fun (name, c) => name :: c.states.toList.map (·.id)

theorem compose_ids (id : String) (parts : List (String × Chart)) :
    (compose id parts).states.toList.map (·.id) = composeIds id parts := by
  have : ∀ (parts : List (String × Chart)) (q m : Nat), (joinStates q m parts).map (·.id) =
      parts.flatMap fun (name, c) => name :: c.states.toList.map (·.id) := by
    intro parts
    induction parts with
    | nil => intro _ _; rfl
    | cons a rest ih =>
      intro q m
      simp only [joinStates, List.map_append, List.map_cons, List.map_map, ih,
        List.flatMap_cons, Chart.region]
      rfl
  simp [compose, composeIds, this]

theorem root_above {s : Nat} (hwf : ∀ p ∈ parts, p.2.WF) (hs : s < (compose id parts).size)
    (h0 : s ≠ 0) : (compose id parts).isDescendant s 0 = true := by
  rcases compose_cover hs with rfl | ⟨pre, name, c, post, he, h⟩
  · exact absurd rfl h0
  · obtain ⟨P, -⟩ := compose_part (id := id) he
    rw [isDescendant_iff]
    rcases h with rfl | ⟨s', hs', rfl⟩
    · simp [P.region_ancestors]
    · rw [P.ancestors_eq (hwf (name, c) (by simp [he])) s' hs']
      simp

/-- **Joining well-formed charts gives a well-formed chart**, when there is a
part and no id occurs twice. -/
theorem compose_wf (hne : parts ≠ []) (hwf : ∀ p ∈ parts, p.2.WF)
    (hids : (composeIds id parts).Nodup) : (compose id parts).WF := by
  have h0 : (compose id parts).st 0 = _ := compose_st_zero
  have hpar0 : (compose id parts).parent 0 = none := by simp [parent, h0]
  have hsize : 0 < (compose id parts).size := by rw [compose_size]; omega
  have hroot := fun {s} hs hs0 => root_above (id := id) (s := s) hwf hs hs0
  refine ⟨?_, fun s hs => ?_, fun t ht => ?_⟩
  · -- The chart-wide conditions.
    have hinit : (compose id parts).initial = [0] := rfl
    simp only [chartOk, hinit, hpar0, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨hsize, rfl⟩, by simp [targetList, increasing, spec, hsize]⟩, rfl⟩,
      fun a ha b hb => ?_⟩
    rw [← compose_ids] at hids
    refine Classical.or_iff_not_imp_left.2 fun hne' e => hne' ?_
    have ha' : a < (compose id parts).states.size := ha
    have hb' : b < (compose id parts).states.size := hb
    simp only [st, Array.getD_eq_getD_getElem?, ha', hb', Array.getElem?_eq_getElem,
      Option.getD_some] at e
    exact (hids.getElem_inj (hi := by simpa using ha') (hj := by simpa using hb')).1
      (by simpa using e)
  · rcases compose_cover hs with rfl | ⟨pre, name, c, post, he, h⟩
    · -- The parallel state.
      have hreg : ∀ x ∈ joinRegions 1 parts, 0 < x ∧ x < (compose id parts).size ∧
          (compose id parts).parent x = some 0 ∧ (compose id parts).isHistory x = false := by
        intro x hx
        obtain ⟨pre, name, c, post, he, rfl⟩ := (mem_joinRegions parts 1).1 hx
        obtain ⟨P, -⟩ := compose_part (id := id) he
        have := P.size
        exact ⟨by omega, by omega, P.region_parent, by simp [isHistory, P.region_kind]⟩
      refine ⟨?_, ?_, by simp [noDefaultCycle, isHistory, kind, h0]⟩
      · simp only [treeOk, h0, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨⟨⟨trivial, fun x hx => ⟨⟨(hreg x hx).1, (hreg x hx).2.1⟩, (hreg x hx).2.2.1⟩⟩,
          increasing_of_pairwise (joinRegions_pairwise parts 1)⟩, by simp⟩, by simp [increasing]⟩
      · have : (compose id parts).childStates 0 ≠ [] := by
          obtain ⟨⟨name, c⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
          refine List.ne_nil_of_mem (a := 1) (List.mem_filter.2 ⟨by simp [h0, joinRegions], ?_⟩)
          simp [(hreg 1 (by simp [joinRegions])).2.2.2]
        simp only [kindOk, h0, Bool.and_eq_true]
        exact ⟨⟨⟨by simpa using this, rfl⟩, rfl⟩, rfl⟩
    · obtain ⟨P, hst⟩ := compose_part (id := id) he
      have hc : c.WF := hwf (name, c) (by simp [he])
      rcases h with rfl | ⟨s', hs', rfl⟩
      · -- A region.
        have hq := P.pos
        have hPs := P.size
        have hchart := hc.1
        simp only [chartOk, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
          at hchart
        refine ⟨?_, ?_, by simp [noDefaultCycle, isHistory, P.region_kind]⟩
        · simp only [treeOk, hst, Chart.region, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq, beq_iff_eq]
          refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, by simp⟩, by simp [increasing]⟩
          · simp only [h0, isHistory, kind, decide_eq_true_eq, Bool.not_false,
              Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem]
            refine ⟨⟨⟨hq, trivial⟩, (mem_joinRegions parts 1).2 ⟨pre, name, c, post, he, rfl⟩⟩, ?_⟩
            by_cases h1 : 1 + width pre - 1 = 0
            · exact Or.inl h1
            · exact Or.inr (hroot (by omega) h1)
          · intro y hy
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            obtain ⟨hxl, hxp⟩ := c.mem_topLevel_iff.1 hx
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [P.parent_eq hxl, hxp]
          · rw [Embeds.increasing_moved]
            exact increasing_of_pairwise (List.pairwise_lt_range.filter _)
        · have htop : (compose id parts).childStates (1 + width pre) ≠ [] := by
            rw [P.region_childStates hc]
            simpa using List.ne_nil_of_mem (c.mem_topLevel_iff.2 ⟨hchart.1.1.1.1, hchart.1.2⟩)
          have hini : c.initial ≠ [] := by simpa using hchart.1.1.1.2
          simp only [kindOk, hst, Chart.region, Bool.and_eq_true, List.all_eq_true]
          refine ⟨⟨⟨⟨by simpa using htop, by simpa using hini⟩,
            P.targetList_moved hc hchart.1.1.2⟩, fun y hy => ?_⟩, rfl⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact P.below_region hc (c.initial_lt hc hx)
      · exact ⟨P.treeOk_moved hc hs', P.kindOk_moved hc hs', P.noDefaultCycle_moved hc hs'⟩
  · obtain ⟨pre, name, c, post, he, t', ht', rfl⟩ := compose_tcover ht
    obtain ⟨P, -⟩ := compose_part (id := id) he
    exact P.transitionOk_moved (hwf (name, c) (by simp [he])) ht'

/-! ## A run of the composed chart, seen inside a part -/

theorem width_append (a b : List (String × Chart)) : width (a ++ b) = width a + width b := by
  induction a with
  | nil => simp [width]
  | cons p a ih => simp only [List.cons_append, width, ih]; omega

theorem twidth_append (a b : List (String × Chart)) : twidth (a ++ b) = twidth a + twidth b := by
  induction a with
  | nil => simp [twidth]
  | cons p a ih => simp only [List.cons_append, twidth, ih]; omega

/-- Two parts of one list are the same, or one comes wholly before the
other. -/
theorem parts_apart {pre post pre' post' : List (String × Chart)} {name name' : String}
    {c c' : Chart} (h : pre ++ (name, c) :: post = pre' ++ (name', c') :: post') :
    (pre = pre' ∧ c = c') ∨ width pre + 1 + c.size ≤ width pre' ∨
      width pre' + 1 + c'.size ≤ width pre := by
  rcases List.append_eq_append_iff.1 h with ⟨l, rfl, h2⟩ | ⟨l, rfl, h2⟩
  · cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2
      exact Or.inl ⟨by simp, h2.1.2⟩
    | cons p l =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [← h2.1]
      refine Or.inr (Or.inl ?_)
      rw [width_append, width]
      omega
  · cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2
      exact Or.inl ⟨by simp, h2.1.2.symm⟩
    | cons p l =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [← h2.1]
      refine Or.inr (Or.inr ?_)
      rw [width_append, width]
      omega

variable {J c : Chart} {q m : Nat}

theorem Part.of_below (hJ : J.WF) (hc : c.WF) (P : Part J c q m) {x : Nat}
    (h : J.isDescendant x q = true) : ∃ y, y < c.size ∧ x = y + (q + 1) := by
  obtain ⟨ch, hch, hu⟩ := J.exists_child_toward h
  have hmem := (J.parent_facts hJ (J.lt_size_of_parent hch) hch).2.2
  obtain ⟨name, hr⟩ := P.region
  simp only [hr, Chart.region] at hmem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hmem
  have hyl := (c.mem_topLevel_iff.1 hy).1
  rcases hu with rfl | hu
  · exact ⟨y, hyl, rfl⟩
  · exact (P.embeds hc).of_below hJ hyl hu

theorem Part.region' (hJ : J.WF) (hc : c.WF) (P : Part J c q m) : (P.embeds hc).Region q :=
  ⟨⟨[0], rfl⟩, by simp [isCompound, P.region_kind], fun _ h => P.of_below hJ hc h⟩

/-- **No transition of a composed chart crosses the boundary of a part.** -/
theorem compose_local (hJ : (compose id parts).WF) (hwf : ∀ p ∈ parts, p.2.WF)
    {pre post : List (String × Chart)} {name : String} {c : Chart} (hc : c.WF)
    (h : parts = pre ++ (name, c) :: post) {t : Nat} (ht : t < (compose id parts).tsize) :
    ((compose_part (id := id) h).1.embeds hc).Local (1 + width pre) t := by
  obtain ⟨pre', name', c', post', he, t', ht', rfl⟩ := compose_tcover ht
  have hc' : c'.WF := hwf (name', c') (by simp [he])
  obtain ⟨P', -⟩ := compose_part (id := id) he
  obtain ⟨P, -⟩ := compose_part (id := id) h
  have E' := P'.embeds hc'
  have hlt := fun x hx => c'.transition_target_lt hc' (x := x) ht' hx
  have hap := parts_apart (h.symm.trans he)
  by_cases hsame : pre = pre' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := hsame
    exact Or.inl ⟨t', ht', rfl, by rw [P'.tr t' ht', Transition.moved],
      by rw [P'.tr t' ht', Transition.moved], hlt, Or.inr (Or.inr (P'.region' hJ hc'))⟩
  · have hap := hap.resolve_left hsame
    refine Or.inr ⟨?_, Or.inr ⟨1 + width pre', ⟨by simp [isCompound, P'.region_kind], ?_, ?_⟩,
      fun y hy => ?_⟩⟩
    · have := E'.source t' ht'
      have hs := E'.source_lt t' ht'
      simp only [Embeds.own, Embeds.inPart, this, decide_eq_false_iff_not]
      omega
    · rw [P'.tr t' ht', Transition.moved]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact P'.below_region hc' (hlt y hy)
    · rw [P'.tr t' ht', Transition.moved]
      exact Or.inl (P'.below_region hc' (E'.source_lt t' ht'))
    · refine Bool.eq_false_iff.2 fun hd => ?_
      obtain ⟨z, hz, e⟩ := P'.of_below hJ hc' hd
      omega

/-! ### The first entry -/

theorem effTargets_state {c : Chart} {s : Nat} (r : Record) (hs : c.isHistory s = false) :
    c.effTargets r [s] = [s] ∧ c.effDefaults r [s] = [] := by
  simp [effTargets, effDefaults, histFuel, effTargetsAux, effDefaultsAux, hs, addOrd]

/-- The first entry of the composed chart is, inside a part, the first entry
of the part: the states, the defaults and the default content. -/
theorem compose_firstEntry (hJ : (compose id parts).WF)
    {pre post : List (String × Chart)} {name : String} {c : Chart} (hc : c.WF)
    (h : parts = pre ++ (name, c) :: post) :
    ((compose_part (id := id) h).1.embeds hc).Sees
      ((compose id parts).entrySet [] [({ source := 0, targets := [0] }, .root)])
      (c.entrySet [] [({ source := 0, targets := c.initial }, .root)]) := by
  obtain ⟨P, hst⟩ := compose_part (id := id) h
  generalize hq : 1 + width pre = q at P hst
  generalize twidth pre = m at P
  have E := P.embeds hc
  have h0 : (compose id parts).st 0 = _ := compose_st_zero
  generalize hJe : compose id parts = J at *
  have hJr := J.recordBelow_nil
  have hnil : E.Holds [] [] := ⟨fun _ _ => rfl, c.recordBelow_nil⟩
  have hk0 : J.kind 0 = .parallel := P.root.1
  have hh0 : J.isHistory 0 = false := by simp [isHistory, hk0]
  have hc0 : J.isCompound 0 = false := by simp [isCompound, hk0]
  have hp0 : J.isParallel 0 = true := by simp [isParallel, hk0]
  have hhq : J.isHistory q = false := by simp [isHistory, P.region_kind]
  have hcq : J.isCompound q = true := by simp [isCompound, P.region_kind]
  have hini : (J.st q).initial = c.initial.map (· + (q + 1)) := by
    obtain ⟨name, hr⟩ := P.region
    rw [hr, Chart.region]
  have hil : ∀ x ∈ c.initial, x < c.size := fun x hx => c.initial_lt hc hx
  obtain ⟨t1, t2⟩ := E.effTargets_eq hc hnil hil
  have hlt := E.effTargets_lt hc c.recordBelow_nil hil
  -- What the region enters is what the part enters first.
  have hregion : ∀ F e, c.entryFuel ≤ F → E.Sees e {} →
      E.Sees (J.addDesc [] .root (F + 1) q e)
        (c.entrySet [] [({ source := 0, targets := c.initial }, .root)]) := by
    intro F e hF he
    have big := Embeds.entryFuel_big c
    obtain ⟨kD, kA⟩ := E.entry_sees hJ hc hnil (d := .root) (D := .root) (fun _ _ => rfl)
      c.entryFuel F hF
    rw [addDesc]
    simp only [hhq, hcq, Bool.false_eq_true, ite_false, ite_true, hini, t1, t2]
    unfold entrySet
    simp only [List.foldl_cons, List.foldl_nil]
    refine E.fold_sees (fun e e' x hx he => kA x .root (.state q) e e' (hlt x hx)
      (E.ancestorsWithin_eq (hlt x hx) (Or.inr ⟨rfl, P.region' hJ hc⟩) rfl fun _ _ => rfl)
      (by omega) (fun _ _ _ _ => by omega) he)
      (E.fold_sees (fun e e' x hx he => kD x e e' (hlt x hx) (by omega) he) ?_)
    have out : ∀ (l : List Nat), E.View l [] → E.View (ins q l) [] := fun l hl =>
      ⟨hl.1, fun y hy => by
        rw [mem_ins, ← hl.2 y hy]
        exact or_iff_right (by omega)⟩
    exact ⟨out _ he.states, out _ he.defaultEntry,
      he.historyContent.union fun y hy => E.effDefaults_lt hc hil y hy⟩
  -- The other regions enter nothing of the part.
  have hother : ∀ F e e' ch, ch ∈ J.childStates 0 → ch ≠ q → E.Sees e e' →
      E.Sees (if e.states.any (fun x => J.isDescendant x ch) then e
        else J.addDesc [] .root F ch e) e' := by
    intro F e e' ch hch hne he
    split
    · exact he
    have hpc := ((J.mem_childStates_iff hJ).1 hch).1
    refine he.adds ((entry_adds hJ hJr (Z := fun x => J.Under x ch)
      (fun x y h1 h2 => Or.inr (J.desc_of_desc_under h1 h2)) .root F).1 ch e
      (J.lt_size_of_parent hpc) (Or.inl rfl)) fun y hy hu => hne ?_
    exact J.child_unique hJ hpc P.region_parent hu (Or.inr (P.below_region hc hy))
  obtain ⟨F, hF, hFle⟩ : ∃ F, J.entryFuel = F + 1 + 1 ∧ c.entryFuel ≤ F := by
    have h1 : c.size + 2 ≤ J.size + 1 := by have := P.size; omega
    have h2 := Nat.mul_le_mul h1 h1
    have h3 : (c.size + 2) * (c.size + 2) =
        (c.size + 1) * (c.size + 1) + 2 * c.size + 3 := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    refine ⟨J.entryFuel - 2, ?_, ?_⟩ <;>
      simp only [entryFuel, Nat.mul_assoc] <;> omega
  obtain ⟨e1, e2⟩ := effTargets_state (c := J) [] hh0
  have hanc0 : J.ancestorsWithin 0 .root .root = [] := by
    simp [ancestorsWithin, properAncestors,
      J.ancestors_of_not_parent (s := 0) (by simp [P.root.2.1])]
  unfold entrySet at hregion ⊢
  simp only [List.foldl_cons, List.foldl_nil, e1, e2, hF] at hregion ⊢
  rw [addAnc, hanc0, List.foldl_nil, addDesc]
  simp only [hh0, hc0, hp0, Bool.false_eq_true, ite_false, ite_true]
  have hmem : q ∈ J.childStates 0 :=
    (J.mem_childStates_iff hJ).2 ⟨P.region_parent, hhq⟩
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
  have hsort : (J.childStates 0).Pairwise (· < ·) := by
    have := J.treeOk_of hJ (s := 0) (by have := P.size; omega)
    simp only [treeOk, Bool.and_eq_true] at this
    exact (increasing_pairwise this.1.1.2).filter _
  rw [hl, List.pairwise_append, List.pairwise_cons] at hsort
  have h1 : ∀ x ∈ l1, x ≠ q := fun x hx => Nat.ne_of_lt (hsort.2.2 x hx q (by simp))
  have h2 : ∀ x ∈ l2, x ≠ q := fun x hx => (Nat.ne_of_lt (hsort.2.1.1 x hx)).symm
  have mem1 : ∀ x ∈ l1, x ∈ J.childStates 0 := fun x hx => by rw [hl]; simp [hx]
  have mem2 : ∀ x ∈ l2, x ∈ J.childStates 0 := fun x hx => by rw [hl]; simp [hx]
  rw [hl, List.foldl_append, List.foldl_cons]
  refine foldl_inv (fun e => E.Sees e _) ?_ fun e x hx he =>
    hother _ e _ x (mem2 x hx) (h2 x hx) he
  have hbefore : E.Sees (l1.foldl (fun (e : Entering) ch =>
      if e.states.any (fun x => J.isDescendant x ch) then e
      else J.addDesc [] .root (F + 1) ch e)
      { states := ins 0 [], defaultEntry := [], historyContent := union [] [] }) {} := by
    refine foldl_inv (fun e => E.Sees e _) ?_ fun e x hx he =>
      hother _ e _ x (mem1 x hx) (h1 x hx) he
    exact ⟨⟨by simp, fun y hy => by simp [ins]⟩, Embeds.Sees.nil.2, Embeds.Sees.nil.3⟩
  have hno : (l1.foldl (fun (e : Entering) ch =>
      if e.states.any (fun x => J.isDescendant x ch) then e
      else J.addDesc [] .root (F + 1) ch e)
      { states := ins 0 [], defaultEntry := [], historyContent := union [] [] }).states.any
        (fun x => J.isDescendant x q) = false := by
    refine Bool.eq_false_iff.2 fun hany => ?_
    obtain ⟨x, hx, hd⟩ := List.any_eq_true.1 hany
    obtain ⟨y, hy, rfl⟩ := P.of_below hJ hc hd
    exact absurd ((hbefore.states.2 y hy).1 hx) (by simp)
  rw [hno]
  exact hregion F _ hFle hbefore
theorem compose_first (hJ : (compose id parts).WF)
    {pre post : List (String × Chart)} {name : String} {c : Chart} (hc : c.WF)
    (h : parts = pre ++ (name, c) :: post) :
    ((compose_part (id := id) h).1.embeds hc).Shadow (compose id parts).firstEntry.pair
      c.firstEntry.pair := by
  have hent := compose_firstEntry hJ hc h
  unfold firstEntry
  dsimp only
  rw [show (compose id parts).initial = [0] from rfl]
  obtain ⟨a1, a2, a3⟩ := (compose id parts).enterStates_config { config := [], history := [] }
    ((compose id parts).entrySet [] [({ source := 0, targets := [0] }, .root)])
  obtain ⟨b1, b2, b3⟩ := c.enterStates_config { config := [], history := [] }
    (c.entrySet [] [({ source := 0, targets := c.initial }, .root)])
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, a2 .nil, b2 .nil, ?_, ?_⟩
  · exact hent.states.1 y (((b1 y).1 hy).resolve_left (by simp))
  · refine (a1 _).trans (Iff.trans ?_ (b1 y).symm)
    simpa using hent.states.2 y hy
  · rw [Run.pair, Run.pair, a3, b3]
    exact ⟨fun _ _ => rfl, c.recordBelow_nil⟩
  · rw [Run.pair, a3]
    exact (compose id parts).recordBelow_nil

/-! ### Every run -/

theorem enabled_lt {J : Chart} (hJ : J.WF) {g : Guards} {cfg : List Nat} {ev : Option String}
    {t : Nat} (ht : t ∈ J.enabled g cfg ev) : t < J.tsize := by
  obtain ⟨s, -, hf⟩ := J.mem_enabled t ht
  obtain ⟨a, -, ha⟩ := J.firstEnabled_source hf
  exact (J.trans_facts hJ (Embeds.lt_size_of_transition ha) ha).1

theorem microstepCore_nil {c : Chart} (p : Pair) (ev : Option String) :
    (c.microstepCore (Run.ofPair p) ev []).pair = p := rfl

/-- **Every pair a run of the composed chart reaches is, inside each part, a
pair a run of the part reaches.** -/
theorem compose_shadow (hJ : (compose id parts).WF) (hwf : ∀ p ∈ parts, p.2.WF)
    {pre post : List (String × Chart)} {name : String} {c : Chart} (hc : c.WF)
    (hsep : c.HistorySeparated) (h : parts = pre ++ (name, c) :: post) {p : Pair}
    (hp : (compose id parts).Reaches p) :
    ∃ p', c.Reaches p' ∧ ((compose_part (id := id) h).1.embeds hc).Shadow p p' := by
  induction hp with
  | first => exact ⟨_, .first, compose_first hJ hc h⟩
  | @micro p g ev _ _ _ ih =>
    obtain ⟨p', hr, hs⟩ := ih
    have hnext := Embeds.microstep_shadow hJ hc (p := Run.ofPair p) (p' := Run.ofPair p') hs
      (g := g) (ev := ev)
      fun t ht => compose_local hJ hwf hc h (enabled_lt hJ ht)
    by_cases h0 : c.select g p'.config p'.history ev = []
    · rw [show c.select g (Run.ofPair p').config (Run.ofPair p').history ev = [] from h0,
        microstepCore_nil] at hnext
      exact ⟨p', hr, hnext⟩
    · refine ⟨_, .micro g ev hr ?_ h0, hnext⟩
      exact Bool.eq_false_iff.2 fun hh =>
        h0 (select_of_halted hc (c.reaches_legal hc hsep hr) hh g _ ev)

end Chart
end ScxmlCore
