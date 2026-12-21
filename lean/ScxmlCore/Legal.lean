import ScxmlCore.Selection

/-!
# Legal configurations

`Chart.Legal`: a legal state configuration in the sense of section 3.11 of
the Recommendation, as a set of positions: every state of it is a state of
the chart and not a history state, the parent of every state of it is in it,
exactly one child of each compound state of it is in it, every child of each
parallel state of it is in it, and exactly one top-level state is in it (the
root, the `<scxml>` element, is active and holds one child).

`Chart.Apart` is the relation of two states of a legal state specification:
neither is an ancestor of the other and their nearest common ancestor is a
parallel state. `Chart.HistorySeparated` is the condition on lists of
targets that name history states under which the proofs hold. In every list
of targets the chart writes, a history state stands for its parent, and that
parent must be apart from every other state of the list, with three
exceptions: two history states of one parent and one kind whose defaults are
apart (`Chart.twins`); a history state beside a state each of its records
holds (`Chart.beside`); and, in an initial list or the targets of a
transition from outside the outer parent, the history states of nested
parents whose records come from one configuration (`Chart.nestPair`). The
condition is sufficient for section 3.11's rule and stricter than it. It
refuses some lists the rule allows, such as a shallow and a deep history
state of one parent whose children are all atomic, and the theorem says
nothing of a chart that writes one.

This module holds the definitions and the facts about the tree they rest on;
`ScxmlCore/Configuration.lean` proves that every configuration a run of
the model reaches is legal on a chart that satisfies `Chart.WF` and
`Chart.HistorySeparated`.
-/

namespace ScxmlCore

/-- Every two states of the list, in the order written, satisfy `R`. -/
def allPairs (R : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: rest => rest.all (fun b => R a b) && allPairs R rest

theorem allPairs_pairwise {R : Nat → Nat → Bool} :
    ∀ {l : List Nat}, allPairs R l = true → l.Pairwise (fun a b => R a b = true)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, allPairs_pairwise h.2⟩

namespace Chart

variable (c : Chart)

/-! ## Definitions -/

/-- A legal state configuration (section 3.11). -/
structure Legal (cfg : List Nat) : Prop where
  /-- Every state of it is a state of the chart and not a history state. -/
  states : ∀ x ∈ cfg, x < c.size ∧ c.isHistory x = false
  /-- It holds the parent of every state of it. -/
  parent : ∀ x ∈ cfg, ∀ p, c.parent x = some p → p ∈ cfg
  /-- It holds exactly one child of each compound state of it. -/
  compound : ∀ s ∈ cfg, c.isCompound s = true →
    ∃ x ∈ c.childStates s, x ∈ cfg ∧ ∀ y ∈ c.childStates s, y ∈ cfg → y = x
  /-- It holds every child of each parallel state of it. -/
  parallel : ∀ s ∈ cfg, c.isParallel s = true → ∀ x ∈ c.childStates s, x ∈ cfg
  /-- It holds exactly one top-level state. -/
  root : ∃ x ∈ c.topLevel, x ∈ cfg ∧ ∀ y ∈ c.topLevel, y ∈ cfg → y = x

/-- `Legal` as a `Bool`, for `#guard`. -/
def legal (cfg : List Nat) : Bool :=
  cfg.all (fun x => decide (x < c.size) && !c.isHistory x &&
      (c.parent x).all (fun p => cfg.contains p)) &&
    cfg.all (fun s => !c.isCompound s ||
      (c.childStates s).any (fun x => cfg.contains x &&
        (c.childStates s).all (fun y => !cfg.contains y || y == x))) &&
    cfg.all (fun s => !c.isParallel s || (c.childStates s).all (fun x => cfg.contains x)) &&
    c.topLevel.any (fun x => cfg.contains x &&
      c.topLevel.all (fun y => !cfg.contains y || y == x))

theorem legal_iff (cfg : List Nat) : c.legal cfg = true ↔ c.Legal cfg := by
  constructor
  · intro h
    simp only [legal, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq,
      Option.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨fun x hx => ⟨(h1 x hx).1.1, (h1 x hx).1.2⟩,
      fun x hx p hp => (h1 x hx).2 p hp, fun s hs hc => ?_, fun s hs hp => ?_, ?_⟩
    · rcases h2 s hs with h | ⟨x, hx, hxc, hu⟩
      · simp_all
      · exact ⟨x, hx, hxc, fun y hy hyc => by simpa [hyc] using hu y hy⟩
    · rcases h3 s hs with h | h
      · simp_all
      · exact h
    · obtain ⟨x, hx, hxc, hu⟩ := h4
      exact ⟨x, hx, hxc, fun y hy hyc => by simpa [hyc] using hu y hy⟩
  · intro h
    simp only [legal, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq,
      Option.all_eq_true]
    refine ⟨⟨⟨fun x hx => ⟨h.states x hx, fun p hp => h.parent x hx p hp⟩, fun s hs => ?_⟩,
      fun s hs => ?_⟩, ?_⟩
    · cases hc : c.isCompound s
      · exact Or.inl rfl
      · obtain ⟨x, hx, hxc, hu⟩ := h.compound s hs hc
        exact Or.inr ⟨x, hx, hxc, fun y hy => by
          by_cases hyc : y ∈ cfg
          · exact Or.inr (hu y hy hyc)
          · exact Or.inl (decide_eq_false hyc)⟩
    · cases hp : c.isParallel s
      · exact Or.inl rfl
      · exact Or.inr (h.parallel s hs hp)
    · obtain ⟨x, hx, hxc, hu⟩ := h.root
      exact ⟨x, hx, hxc, fun y hy => by
        by_cases hyc : y ∈ cfg
        · exact Or.inr (hu y hy hyc)
        · exact Or.inl (decide_eq_false hyc)⟩

/-- Two states of a legal state specification (section 3.11): neither is a
descendant of the other, and their nearest common ancestor is a parallel
state, so they can be active together. -/
def Apart (x y : Nat) : Prop :=
  c.isDescendant x y = false ∧ c.isDescendant y x = false ∧ c.commonParallel x y = true

/-- Every two distinct states of the list are apart. -/
def Compatible (l : List Nat) : Prop := ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c.Apart x y

/-- What a state stands for in a list of targets: a history state its
parent, every other state itself. -/
def anchor (x : Nat) : Nat :=
  if c.isHistory x then (c.parent x).getD x else x

/-- `Apart` as a `Bool`. -/
def apart (x y : Nat) : Bool :=
  !c.isDescendant x y && !c.isDescendant y x && c.commonParallel x y

/-- Two history states of one parent and of one kind whose defaults name no
history state and are apart where they differ. Each exit of the parent
records both from one configuration, so they restore the same states, and
before any exit their defaults enter states that can be active together. -/
def twins (a b : Nat) : Bool :=
  c.isHistory a && c.kind a == c.kind b && c.parent a == c.parent b &&
    (c.historyDefault a).1.all (fun x => !c.isHistory x) &&
    (c.historyDefault b).1.all (fun x => !c.isHistory x) &&
    (c.historyDefault a).1.all (fun x => (c.historyDefault b).1.all (fun y =>
        x == y || c.apart x y))

/-- `forcedAux n p x`: the walk up from `x` reaches `p` within `n` steps,
and each state it passes above `x`, `p` included, is a parallel state or has
the one before it as its only child that is not a history state. -/
def forcedAux : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, p, x =>
    match c.parent x with
    | none => false
    | some q => (c.isParallel q || c.childStates q == [x]) && (q == p || forcedAux n p q)

/-- `x` lies below `p`, and every legal configuration that holds `p` holds
`x`: each state from `x`'s parent up to `p` is a parallel state or has one
child that is not a history state. -/
def forced (p x : Nat) : Bool := c.forcedAux c.size p x

/-- A history state `a` beside a state `b` that each of its records restores
and its default leaves apart: `b` is not a history state, lies below `a`'s
parent `p`, and every legal configuration that holds `p` holds it; `a` is
deep and `b` atomic, or `a` is shallow and `b` a child of `p`; and `a`'s
default names no history state, and each state it names is `b` or apart
from `b`. -/
def beside (a b : Nat) : Bool :=
  c.isHistory a && !c.isHistory b &&
    (match c.parent a with
      | none => false
      | some p => c.forced p b &&
        (if c.kind a = .history .deep then c.isAtomic b else c.parent b == some p)) &&
    (c.historyDefault a).1.all (fun d => !c.isHistory d && (d == b || c.apart d b))

/-- Two states of a list of targets: two states that are not history states,
which `Chart.specPair` judges; `twins`; states whose anchors are distinct
and apart; or a history state `beside` a state. -/
def separatedPair (a b : Nat) : Bool :=
  (!c.isHistory a && !c.isHistory b) || c.twins a b ||
    (c.anchor a != c.anchor b && c.apart (c.anchor a) (c.anchor b)) ||
    c.beside a b || c.beside b a

/-- Every two states of the list form a `separatedPair`. -/
def separated : List Nat → Bool
  | [] => true
  | a :: rest => rest.all (fun b => c.separatedPair a b) && separated rest

/-- History states of nested parents whose records, taken from one
configuration, enter states apart: `a` is a deep history state of `p`, and
`b` a history state of a state `q` that every legal configuration holding
`p` holds (`forced`), deep, or shallow with children that are all atomic;
neither default names a history state, and the states the two defaults
name are one state or apart. -/
def nestPair (a b : Nat) : Bool :=
  c.isHistory a && c.isHistory b && c.kind a == .history .deep &&
    (match c.parent a, c.parent b with
      | some p, some q => c.forced p q &&
        (c.kind b == .history .deep || (c.childStates q).all c.isAtomic)
      | _, _ => false) &&
    (c.historyDefault a).1.all (fun x => !c.isHistory x) &&
    (c.historyDefault b).1.all (fun x => !c.isHistory x) &&
    (c.historyDefault a).1.all (fun x => (c.historyDefault b).1.all (fun y =>
        x == y || c.apart x y))

/-- Two states of an initial list: a `separatedPair`, or a `nestPair` in
either order. An initial list is taken when nothing below the state that
writes it is active, so the records of nested parents below it agree. -/
def initialPair (a b : Nat) : Bool :=
  c.separatedPair a b || c.nestPair a b || c.nestPair b a

/-- `s` lies outside the parent of the history state `a`: it is neither
the parent nor below it. -/
def outside (s a : Nat) : Bool :=
  match c.parent a with
  | some p => !(s == p || c.isDescendant s p)
  | none => false

/-- Two targets of a transition from `s`: a `separatedPair`, or a
`nestPair`, in either order, whose outer parent does not hold `s`. The
transition then exits the outer parent if it is active, so the records of
nested parents agree when the entry reads them. -/
def rowPair (s a b : Nat) : Bool :=
  c.separatedPair a b || (c.nestPair a b && c.outside s a) || (c.nestPair b a && c.outside s b)

/-- A condition on the history states of the lists of targets, sufficient
for the proofs and stricter than section 3.11's rule for targets: the
chart's initial list and the initial list of each state are pairwise
`initialPair`, the default each history state writes is `separated`, and
the targets of each transition are pairwise `rowPair` from its source. -/
def HistorySeparated : Prop :=
  allPairs c.initialPair c.initial = true ∧
  (∀ s, s < c.size →
    allPairs c.initialPair (c.st s).initial = true ∧ c.separated (c.writtenTargets s) = true) ∧
  (∀ t, t < c.tsize → allPairs (c.rowPair (c.tr t).source) (c.tr t).targets = true)

instance : Decidable c.HistorySeparated := by
  unfold HistorySeparated
  exact inferInstance

/-- `HistorySeparated` as a `Bool`, for `#guard`. -/
def historySeparated : Bool := decide c.HistorySeparated

theorem apart_iff {x y : Nat} : c.apart x y = true ↔ c.Apart x y := by
  simp [apart, Apart, and_assoc]

/-! ## The tree of a well-formed chart -/

/-- `x` is `s` or a descendant of `s`: it lies in the subtree of `s`. -/
def Under (x s : Nat) : Prop := x = s ∨ c.isDescendant x s = true

theorem Under.refl (s : Nat) : c.Under s s := Or.inl rfl

theorem Under.of_desc {x s : Nat} (h : c.isDescendant x s = true) : c.Under x s := Or.inr h

theorem Under.trans {x y s : Nat} (h1 : c.Under x y) (h2 : c.Under y s) : c.Under x s := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (c.isDescendant_trans h1 h2)

theorem desc_of_under_desc {x y s : Nat} (h1 : c.Under x y) (h2 : c.isDescendant y s = true) :
    c.isDescendant x s = true := by
  rcases h1 with rfl | h1
  · exact h2
  · exact c.isDescendant_trans h1 h2

theorem desc_of_desc_under {x y s : Nat} (h1 : c.isDescendant x y = true) (h2 : c.Under y s) :
    c.isDescendant x s = true := by
  rcases h2 with rfl | h2
  · exact h1
  · exact c.isDescendant_trans h1 h2

theorem Under.le {x s : Nat} (h : c.Under x s) : s ≤ x := by
  rcases h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (c.lt_of_isDescendant h)

theorem not_desc_self (x : Nat) : c.isDescendant x x = false :=
  Bool.eq_false_iff.2 fun h => Nat.lt_irrefl _ (c.lt_of_isDescendant h)

theorem not_desc_of_under {x s : Nat} (h : c.Under x s) : c.isDescendant s x = false :=
  Bool.eq_false_iff.2 fun h' => by
    have := c.lt_of_isDescendant h'
    have := h.le
    omega

/-- Two states above one state are one above the other. -/
theorem under_comparable {x a b : Nat} (ha : c.Under x a) (hb : c.Under x b) :
    c.Under a b ∨ c.Under b a := by
  rcases ha with rfl | ha
  · exact Or.inl hb
  · rcases hb with rfl | hb
    · exact Or.inr (Or.inr ha)
    · rcases c.ancestors_comparable (c.isDescendant_iff.1 ha) (c.isDescendant_iff.1 hb) with
        rfl | h | h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (c.isDescendant_iff.2 h))
      · exact Or.inl (Or.inr (c.isDescendant_iff.2 h))

theorem isDescendant_iff_parent {x s : Nat} :
    c.isDescendant x s = true ↔ ∃ p, c.parent x = some p ∧ p < x ∧ c.Under p s := by
  rw [c.isDescendant_iff, c.mem_ancestors_iff]
  constructor
  · rintro ⟨p, hp, hlt, h⟩
    exact ⟨p, hp, hlt, h.imp Eq.symm c.isDescendant_iff.2⟩
  · rintro ⟨p, hp, hlt, h⟩
    exact ⟨p, hp, hlt, h.imp Eq.symm c.isDescendant_iff.1⟩

theorem parent_lt (hwf : c.WF) {s p : Nat} (hp : c.parent s = some p) : p < s :=
  (c.parent_facts hwf (c.lt_size_of_parent hp) hp).1

theorem isDescendant_of_parent (hwf : c.WF) {s p : Nat} (hp : c.parent s = some p) :
    c.isDescendant s p = true :=
  c.isDescendant_iff_parent.2 ⟨p, hp, c.parent_lt hwf hp, Or.inl rfl⟩

/-- The child of `q` on the way down to a descendant `x` of `q`. -/
theorem exists_child_toward {x q : Nat} (h : c.isDescendant x q = true) :
    ∃ ch, c.parent ch = some q ∧ c.Under x ch := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    obtain ⟨p, hp, hlt, hpq⟩ := c.isDescendant_iff_parent.1 h
    rcases hpq with rfl | hpq
    · exact ⟨x, hp, Or.inl rfl⟩
    · obtain ⟨ch, hch, hu⟩ := ih p hlt hpq
      exact ⟨ch, hch,
        Under.trans c (Or.inr (c.isDescendant_iff_parent.2 ⟨p, hp, hlt, Or.inl rfl⟩)) hu⟩

/-- Two children of one state above one state are the same. -/
theorem child_unique (hwf : c.WF) {x q c1 c2 : Nat} (h1 : c.parent c1 = some q)
    (h2 : c.parent c2 = some q) (hu1 : c.Under x c1) (hu2 : c.Under x c2) : c1 = c2 := by
  have hq1 := c.isDescendant_of_parent hwf h1
  have hq2 := c.isDescendant_of_parent hwf h2
  rcases c.under_comparable hu1 hu2 with h | h
  · rcases h with h | h
    · exact h
    · -- `c1` is below `c2`, so `q`, its parent, is `c2` or below it.
      obtain ⟨p, hp, -, hpu⟩ := c.isDescendant_iff_parent.1 h
      rw [h1] at hp
      cases hp
      exact absurd hpu (by
        intro hu
        have := hu.le
        have := c.lt_of_isDescendant hq2
        omega)
  · rcases h with h | h
    · exact h.symm
    · obtain ⟨p, hp, -, hpu⟩ := c.isDescendant_iff_parent.1 h
      rw [h2] at hp
      cases hp
      exact absurd hpu (by
        intro hu
        have := hu.le
        have := c.lt_of_isDescendant hq1
        omega)

theorem children_of_not_lt {s : Nat} (hs : ¬s < c.size) : (c.st s).children = [] := by
  unfold st Array.getD
  split
  · exact absurd ‹_› hs
  · rfl

theorem mem_childStates_iff (hwf : c.WF) {s x : Nat} :
    x ∈ c.childStates s ↔ c.parent x = some s ∧ c.isHistory x = false := by
  constructor
  · intro h
    have hs : s < c.size := by
      by_cases hs : s < c.size
      · exact hs
      · simp [childStates, c.children_of_not_lt hs] at h
    exact ⟨(c.child_facts hwf hs (c.mem_children_of_mem_childStates h)).2.2,
      by simpa using (List.mem_filter.1 h).2⟩
  · rintro ⟨hp, hh⟩
    exact List.mem_filter.2 ⟨(c.parent_facts hwf (c.lt_size_of_parent hp) hp).2.2, by simp [hh]⟩

theorem mem_topLevel_iff {x : Nat} : x ∈ c.topLevel ↔ x < c.size ∧ c.parent x = none := by
  simp [topLevel]

/-- A top-level state is below no state. -/
theorem not_desc_of_top {x s : Nat} (h : c.parent x = none) : c.isDescendant x s = false :=
  Bool.eq_false_iff.2 fun hd => by
    obtain ⟨p, hp, -⟩ := c.isDescendant_iff_parent.1 hd
    simp [h] at hp

/-- Every state of the chart lies below one top-level state. -/
theorem exists_top (hwf : c.WF) (x : Nat) (hx : x < c.size) :
    ∃ t, c.parent t = none ∧ t < c.size ∧ c.Under x t := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    cases hp : c.parent x with
    | none => exact ⟨x, hp, hx, Or.inl rfl⟩
    | some p =>
      have hlt := c.parent_lt hwf hp
      obtain ⟨t, ht, htl, hu⟩ := ih p hlt (by omega)
      exact ⟨t, ht, htl, Under.trans c (Or.inr (c.isDescendant_of_parent hwf hp)) hu⟩

theorem top_unique {x t1 t2 : Nat} (h1 : c.parent t1 = none) (h2 : c.parent t2 = none)
    (hu1 : c.Under x t1) (hu2 : c.Under x t2) : t1 = t2 := by
  rcases c.under_comparable hu1 hu2 with (h | h) | (h | h)
  · exact h
  · simp [c.not_desc_of_top h1] at h
  · exact h.symm
  · simp [c.not_desc_of_top h2] at h

/-! ## Kinds -/

theorem kind_cases (s : Nat) :
    (c.isAtomic s = true ∧ c.isCompound s = false ∧ c.isParallel s = false ∧
        c.isHistory s = false) ∨
      (c.isCompound s = true ∧ c.isAtomic s = false ∧ c.isParallel s = false ∧
        c.isHistory s = false) ∨
      (c.isParallel s = true ∧ c.isAtomic s = false ∧ c.isCompound s = false ∧
        c.isHistory s = false) ∨
      (c.isHistory s = true ∧ c.isAtomic s = false ∧ c.isCompound s = false ∧
        c.isParallel s = false) := by
  unfold isAtomic isCompound isParallel isHistory
  cases c.kind s <;> simp

/-- A state with a child is a compound or a parallel state. -/
theorem compound_or_parallel_of_child (hwf : c.WF) {x s : Nat} (hp : c.parent x = some s) :
    c.isCompound s = true ∨ c.isParallel s = true := by
  obtain ⟨hlt, hnh, hmem⟩ := c.parent_facts hwf (c.lt_size_of_parent hp) hp
  have hk := c.kindOk_of hwf (Nat.lt_trans hlt (c.lt_size_of_parent hp))
  unfold kindOk at hk
  unfold isCompound isParallel
  cases hkind : (c.st s).kind <;>
    simp_all [kind, isHistory, List.isEmpty_iff]

theorem not_desc_of_atomic (hwf : c.WF) {x s : Nat} (hs : c.isAtomic s = true) :
    c.isDescendant x s = false := Bool.eq_false_iff.2 fun h => by
  obtain ⟨ch, hch, -⟩ := c.exists_child_toward h
  rcases c.compound_or_parallel_of_child hwf hch with h | h <;>
    rcases c.kind_cases s with h' | h' | h' | h' <;> simp_all

theorem childStates_ne_nil (hwf : c.WF) {s : Nat} (hs : s < c.size)
    (h : c.isCompound s = true ∨ c.isParallel s = true) : c.childStates s ≠ [] := by
  have hk := c.kindOk_of hwf hs
  unfold kindOk at hk
  unfold isCompound isParallel kind at h
  cases hkind : (c.st s).kind <;> simp_all [List.isEmpty_iff]

/-! ## The nearest common ancestor -/

theorem find?_max {p : Nat → Bool} :
    ∀ {l : List Nat} {n : Nat}, l.Pairwise (· > ·) → l.find? p = some n →
      ∀ m ∈ l, p m = true → m ≤ n
  | [], _, _, h, _, hm, _ => by simp at hm
  | a :: l, n, hl, h, m, hm, hpm => by
    rw [List.find?_cons] at h
    rw [List.pairwise_cons] at hl
    split at h
    · cases h
      rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hl.1 m hm)
    · rcases List.mem_cons.1 hm with rfl | hm
      · simp_all
      · exact find?_max hl.2 h m hm hpm

theorem nearestCommon_spec {a b n : Nat} (h : c.nearestCommon a b = some n) :
    n ∈ c.ancestors a ∧ n ∈ c.ancestors b ∧
      ∀ m ∈ c.ancestors a, m ∈ c.ancestors b → m ≤ n := by
  unfold nearestCommon at h
  refine ⟨List.mem_of_find?_eq_some h, c.isDescendant_iff.1 (List.find?_some h),
    fun m hm hmb => find?_max (c.ancestors_pairwise a) h m hm (c.isDescendant_iff.2 hmb)⟩

theorem nearestCommon_none {a b : Nat} (h : c.nearestCommon a b = none) :
    ∀ m ∈ c.ancestors a, m ∉ c.ancestors b := by
  unfold nearestCommon at h
  intro m hm hmb
  have := List.find?_eq_none.1 h m hm
  simp [c.isDescendant_iff.2 hmb] at this

theorem nearestCommon_eq {a b n : Nat} (ha : n ∈ c.ancestors a) (hb : n ∈ c.ancestors b)
    (hmax : ∀ m ∈ c.ancestors a, m ∈ c.ancestors b → m ≤ n) : c.nearestCommon a b = some n := by
  cases h : c.nearestCommon a b with
  | none => exact absurd hb (c.nearestCommon_none h n ha)
  | some n' =>
    obtain ⟨h1, h2, h3⟩ := c.nearestCommon_spec h
    have := hmax n' h1 h2
    have := h3 n ha hb
    rw [show n' = n by omega]

theorem nearestCommon_comm (a b : Nat) : c.nearestCommon a b = c.nearestCommon b a := by
  cases h : c.nearestCommon b a with
  | none =>
    cases h' : c.nearestCommon a b with
    | none => rfl
    | some n =>
      obtain ⟨h1, h2, -⟩ := c.nearestCommon_spec h'
      exact absurd h1 (c.nearestCommon_none h n h2)
  | some n =>
    obtain ⟨h1, h2, h3⟩ := c.nearestCommon_spec h
    exact c.nearestCommon_eq h2 h1 fun m hm hmb => h3 m hmb hm

theorem commonParallel_comm (a b : Nat) : c.commonParallel a b = c.commonParallel b a := by
  simp only [commonParallel, c.nearestCommon_comm a b]

theorem Apart.symm {x y : Nat} (h : c.Apart x y) : c.Apart y x :=
  ⟨h.2.1, h.1, by rw [c.commonParallel_comm]; exact h.2.2⟩

theorem commonParallel_iff {a b : Nat} :
    c.commonParallel a b = true ↔ ∃ n, c.nearestCommon a b = some n ∧ c.isParallel n = true := by
  unfold commonParallel
  split <;> simp_all

/-- States apart lie in disjoint subtrees. -/
theorem Apart.disjoint {a b z : Nat} (h : c.Apart a b) (hne : a ≠ b) (ha : c.Under z a)
    (hb : c.Under z b) : False := by
  rcases c.under_comparable ha hb with (e | e) | (e | e)
  · exact hne e
  · simp [h.1] at e
  · exact hne e.symm
  · simp [h.2.1] at e

/-- A state below one of two states apart is apart from the other. -/
theorem Apart.below {a b y : Nat} (h : c.Apart a b) (hne : a ≠ b) (hy : c.Under y a) :
    c.Apart y b := by
  rcases hy with rfl | hy
  · exact h
  obtain ⟨n, hn, hpar⟩ := c.commonParallel_iff.1 h.2.2
  obtain ⟨hna, hnb, hmax⟩ := c.nearestCommon_spec hn
  refine ⟨Bool.eq_false_iff.2 fun hyb => ?_, Bool.eq_false_iff.2 fun hby => ?_,
    c.commonParallel_iff.2 ⟨n, c.nearestCommon_eq
      (c.ancestors_subset (c.isDescendant_iff.1 hy) n hna) hnb fun m hm hmb => ?_, hpar⟩⟩
  · rcases c.ancestors_comparable (c.isDescendant_iff.1 hy) (c.isDescendant_iff.1 hyb) with
      e | e | e
    · exact hne e
    · exact absurd (c.isDescendant_iff.2 e) (by rw [h.2.1]; simp)
    · exact absurd (c.isDescendant_iff.2 e) (by rw [h.1]; simp)
  · exact absurd (c.isDescendant_trans hby hy) (by rw [h.2.1]; simp)
  · rcases c.ancestors_comparable (c.isDescendant_iff.1 hy) hm with e | e | e
    · subst e
      exact absurd (c.isDescendant_iff.2 hmb) (by rw [h.2.1]; simp)
    · exact absurd (c.isDescendant_trans (c.isDescendant_iff.2 hmb) (c.isDescendant_iff.2 e))
        (by rw [h.2.1]; simp)
    · exact hmax m e hmb

/-- States below two distinct states apart are distinct and apart. -/
theorem Apart.under {a b y z : Nat} (h : c.Apart a b) (hne : a ≠ b) (hy : c.Under y a)
    (hz : c.Under z b) : y ≠ z ∧ c.Apart y z := by
  refine ⟨fun e => h.disjoint c hne hy (e ▸ hz), ?_⟩
  have h1 := h.below c hne hy
  have hne' : y ≠ b := fun e => h.disjoint c hne hy (e ▸ Under.refl c b)
  exact (h1.symm.below c (Ne.symm hne') hz).symm

/-- Distinct children of a parallel state are apart. -/
theorem apart_children (hwf : c.WF) {q c1 c2 : Nat} (hq : c.isParallel q = true)
    (h1 : c.parent c1 = some q) (h2 : c.parent c2 = some q) (hne : c1 ≠ c2) :
    c.Apart c1 c2 := by
  have hq1 := c.isDescendant_of_parent hwf h1
  have hq2 := c.isDescendant_of_parent hwf h2
  have nd : ∀ {a b}, c.parent a = some q → c.isDescendant b q = true → a ≠ b →
      c.isDescendant a b = false := fun ha hb hab => Bool.eq_false_iff.2 fun hd => by
    obtain ⟨p, hp, -, hpu⟩ := c.isDescendant_iff_parent.1 hd
    rw [ha] at hp
    cases hp
    have := hpu.le
    have := c.lt_of_isDescendant hb
    omega
  refine ⟨nd h1 hq2 hne, nd h2 hq1 (Ne.symm hne), c.commonParallel_iff.2 ⟨q, ?_, hq⟩⟩
  refine c.nearestCommon_eq (c.isDescendant_iff.1 hq1) (c.isDescendant_iff.1 hq2) fun m hm _ => ?_
  rw [c.ancestors_of_parent h1 (c.parent_lt hwf h1)] at hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (c.lt_of_mem_ancestors hm)

/-- States below distinct children of a state that is not parallel are not
apart. -/
theorem not_apart_of_children (hwf : c.WF) {q c1 c2 x y : Nat} (hq : c.isParallel q = false)
    (h1 : c.parent c1 = some q) (h2 : c.parent c2 = some q) (hne : c1 ≠ c2)
    (hx : c.Under x c1) (hy : c.Under y c2) : ¬c.Apart x y := by
  intro ha
  obtain ⟨n, hn, hpar⟩ := c.commonParallel_iff.1 ha.2.2
  obtain ⟨hnx, hny, hmax⟩ := c.nearestCommon_spec hn
  have hxq := c.desc_of_under_desc hx (c.isDescendant_of_parent hwf h1)
  have hyq := c.desc_of_under_desc hy (c.isDescendant_of_parent hwf h2)
  have hle := hmax q (c.isDescendant_iff.1 hxq) (c.isDescendant_iff.1 hyq)
  rcases c.ancestors_comparable hnx (c.isDescendant_iff.1 hxq) with rfl | e | e
  · simp [hq] at hpar
  · have := c.lt_of_mem_ancestors e
    omega
  · obtain ⟨ch, hch, hu⟩ := c.exists_child_toward (c.isDescendant_iff.2 e)
    have e1 := c.child_unique hwf h1 hch hx (Under.trans c (Or.inr (c.isDescendant_iff.2 hnx)) hu)
    have e2 := c.child_unique hwf h2 hch hy (Under.trans c (Or.inr (c.isDescendant_iff.2 hny)) hu)
    exact hne (e1.trans e2.symm)

/-- States below distinct top-level states are not apart. -/
theorem not_apart_of_tops (hwf : c.WF) {t1 t2 x y : Nat} (h1 : c.parent t1 = none)
    (h2 : c.parent t2 = none) (hne : t1 ≠ t2) (hx : c.Under x t1) (hy : c.Under y t2) :
    ¬c.Apart x y := by
  intro ha
  obtain ⟨n, hn, -⟩ := c.commonParallel_iff.1 ha.2.2
  obtain ⟨hnx, hny, -⟩ := c.nearestCommon_spec hn
  have hnl : n < c.size := Nat.lt_trans (c.lt_of_mem_ancestors hnx)
    (c.lt_size_of_isDescendant (c.isDescendant_iff.2 hnx))
  obtain ⟨t, ht, -, hu⟩ := c.exists_top hwf n hnl
  have e1 := c.top_unique h1 ht hx (Under.trans c (Or.inr (c.isDescendant_iff.2 hnx)) hu)
  have e2 := c.top_unique h2 ht hy (Under.trans c (Or.inr (c.isDescendant_iff.2 hny)) hu)
  exact hne (e1.trans e2.symm)

end Chart
end ScxmlCore
