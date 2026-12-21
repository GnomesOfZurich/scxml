import ScxmlCore.Tree
import ScxmlCore.Run
import ScxmlCore.Closure

/-!
# Lemmas for the proofs

Facts about the list and record helpers of the model, what a well-formed
chart guarantees of positions and kinds, and the first facts about the
reachability closure: every state in it is in range, and the ancestors of a
state in it are in it.
-/

namespace ScxmlCore

/-! ## Lists -/

/-- A property every step of a left fold keeps holds of the fold. -/
theorem foldl_inv {α β : Type} (P : β → Prop) {f : β → α → β} {l : List α} {b : β}
    (hb : P b) (h : ∀ b x, x ∈ l → P b → P (f b x)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (h b y (by simp) hb) (fun b x hx hb => h b x (by simp [hx]) hb)

theorem mem_ins {x y : Nat} {l : List Nat} : y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  fun_induction ins x l <;> grind

theorem ins_nodup {x : Nat} {l : List Nat} (hl : l.Nodup) (hx : x ∉ l) :
    (ins x l).Nodup ∧ (ins x l).length = l.length + 1 := by
  fun_induction ins x l <;> grind [mem_ins]

theorem mem_addOrd {acc : List Nat} {x y : Nat} (h : y ∈ addOrd acc x) : y ∈ acc ∨ y = x := by
  unfold addOrd at h
  split at h <;> simp_all

/-- Every entry of the record after `set` is the new one or was there. -/
theorem Record.mem_set {h : Nat} {v : List Nat} {e : Nat × List Nat} (r : Record) :
    e ∈ r.set h v → e = (h, v) ∨ e ∈ r := by
  fun_induction Record.set r h v <;> grind

/-! ## What a well-formed chart guarantees -/

namespace Chart

variable (c : Chart)

theorem targetList_lt {l : List Nat} (h : c.targetList l = true) {x : Nat} (hx : x ∈ l) :
    x < c.size := by
  simp only [targetList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1 x hx

theorem initial_lt (hwf : c.WF) {x : Nat} (hx : x ∈ c.initial) : x < c.size := by
  have h := hwf.1
  simp only [chartOk, Bool.and_eq_true] at h
  exact c.targetList_lt h.1.1.2 hx

theorem treeOk_of (hwf : c.WF) {s : Nat} (hs : s < c.size) : c.treeOk s = true :=
  (hwf.2.1 s hs).1

theorem kindOk_of (hwf : c.WF) {s : Nat} (hs : s < c.size) : c.kindOk s = true :=
  (hwf.2.1 s hs).2.1

theorem child_facts (hwf : c.WF) {s x : Nat} (hs : s < c.size)
    (hx : x ∈ (c.st s).children) : s < x ∧ x < c.size ∧ c.parent x = some s := by
  have h := c.treeOk_of hwf hs
  simp only [treeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact and_assoc.1 (h.1.1.1.2 x hx)

theorem trans_facts (hwf : c.WF) {s t : Nat} (hs : s < c.size)
    (ht : t ∈ (c.st s).transitions) : t < c.tsize ∧ (c.tr t).source = s := by
  have h := c.treeOk_of hwf hs
  simp only [treeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.2 t ht

theorem parent_facts (hwf : c.WF) {s p : Nat} (hs : s < c.size) (hp : c.parent s = some p) :
    p < s ∧ c.isHistory p = false ∧ s ∈ (c.st p).children := by
  have h := c.treeOk_of hwf hs
  simp only [treeOk, show (c.st s).parent = some p from hp, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem] at h
  grind

theorem transition_target_lt (hwf : c.WF) {t x : Nat} (ht : t < c.tsize)
    (hx : x ∈ (c.tr t).targets) : x < c.size := by
  have h := hwf.2.2 t ht
  simp only [transitionOk, Bool.and_eq_true] at h
  exact c.targetList_lt h.2 hx

theorem kind_of_isCompound {s : Nat} (h : c.isCompound s = true) :
    (c.st s).kind = .compound := by
  simpa [isCompound, kind] using h

theorem compound_initial (hwf : c.WF) {s : Nat} (hs : s < c.size)
    (hc : c.isCompound s = true) : c.targetList (c.st s).initial = true := by
  have h := c.kindOk_of hwf hs
  simp only [kindOk, c.kind_of_isCompound hc, Bool.and_eq_true] at h
  exact h.1.1.2

theorem mem_children_of_mem_childStates {s x : Nat} (h : x ∈ c.childStates s) :
    x ∈ (c.st s).children :=
  (List.mem_filter.1 h).1

/-- The parent of a state that is not a parallel state is a compound state. -/
theorem parent_compound (hwf : c.WF) {h p : Nat} (hh : h < c.size) (hp : c.parent h = some p)
    (hnp : c.isParallel p = false) : c.isCompound p = true := by
  obtain ⟨hph, hnh, hmem⟩ := c.parent_facts hwf hh hp
  have hk := c.kindOk_of hwf (by omega : p < c.size)
  unfold kindOk at hk
  cases hkind : (c.st p).kind <;> simp_all [isCompound, isParallel, isHistory, kind]

theorem written_lt (hwf : c.WF) {h x : Nat} (hh : h < c.size) (hx : x ∈ c.writtenTargets h) :
    x < c.size := by
  unfold writtenTargets at hx
  split at hx
  · rename_i ts rs hd
    have hk := c.kindOk_of hwf hh
    unfold kindOk at hk
    cases hkind : (c.st h).kind <;> cases hpar : (c.st h).parent <;>
      simp only [hkind, hpar, hd, Bool.and_eq_true, reduceCtorEq] at hk <;>
      simp at hk
    exact c.targetList_lt hk.2.1.2 hx
  · simp at hx

theorem substitution_lt (hwf : c.WF) {s x : Nat} (hs : s < c.size)
    (hx : c.substitution s = some x) : x < c.size := by
  unfold substitution firstChild at hx
  split at hx
  · exact (c.child_facts hwf hs (c.mem_children_of_mem_childStates (List.mem_of_mem_head? hx))).2.1
  · simp at hx

/-! ## The closure stays in range and holds ancestors -/

/-- On a well-formed chart every state of the closure is a position of the
chart. -/
theorem InClosure.lt_size (hwf : c.WF) {s : Nat} (h : c.InClosure s) : s < c.size := by
  induction h with
  | @initial s hs => exact c.initial_lt hwf hs
  | @target s t x _ ht hx ih =>
    exact c.transition_target_lt hwf (c.trans_facts hwf ih ht).1 hx
  | @defaultEntry s x _ hc hx ih =>
    exact c.targetList_lt (c.compound_initial hwf ih hc) hx
  | @region s x _ _ hx ih =>
    exact (c.child_facts hwf ih (c.mem_children_of_mem_childStates hx)).2.1
  | @parent s p _ hp ih =>
    have := (c.parent_facts hwf ih hp).1
    omega
  | @written h x _ hx ih => exact c.written_lt hwf ih hx
  | @substituted s x _ _ hx ih => exact c.substitution_lt hwf ih hx

/-- Every ancestor of a state in the closure is in it (clause 5). -/
theorem ancestors_inClosure {s a : Nat} (hs : c.InClosure s) (ha : a ∈ c.ancestors s) :
    c.InClosure a :=
  c.mem_ancestors_induction c.InClosure hs (fun _ _ hx hp _ => .parent hx hp) ha

theorem mem_ancestors_of_mem_ancestorsWithin {s a : Nat} {stop dom : Dom}
    (h : a ∈ c.ancestorsWithin s stop dom) : a ∈ c.ancestors s := by
  unfold ancestorsWithin at h
  have h1 := (List.takeWhile_sublist _).subset h
  unfold properAncestors at h1
  split at h1
  · exact h1
  · split at h1
    · simp at h1
    · exact (List.takeWhile_sublist _).subset h1

end Chart
end ScxmlCore
