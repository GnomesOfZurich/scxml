import ScxmlCore.WellFormed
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
  induction l with
  | nil => simp [ins]
  | cons z zs ih =>
    by_cases h1 : x < z
    · have e : ins x (z :: zs) = x :: z :: zs := by simp [ins, h1]
      rw [e, List.mem_cons]
    · by_cases h2 : x = z
      · subst h2
        have e : ins x (x :: zs) = x :: zs := by simp [ins]
        rw [e, List.mem_cons]
        exact or_self_left.symm
      · have e : ins x (z :: zs) = z :: ins x zs := by simp [ins, h1, h2]
        rw [e, List.mem_cons, List.mem_cons, ih]
        exact or_left_comm

theorem ins_nodup {x : Nat} {l : List Nat} (hl : l.Nodup) (hx : x ∉ l) :
    (ins x l).Nodup ∧ (ins x l).length = l.length + 1 := by
  induction l with
  | nil => simp [ins]
  | cons z zs ih =>
    rw [List.nodup_cons] at hl
    have hxz : x ≠ z := by
      intro h
      apply hx
      simp [h]
    have hxzs : x ∉ zs := by
      intro h
      apply hx
      simp [h]
    by_cases h1 : x < z
    · have e : ins x (z :: zs) = x :: z :: zs := by simp [ins, h1]
      rw [e]
      exact ⟨List.nodup_cons.2 ⟨hx, List.nodup_cons.2 hl⟩, rfl⟩
    · have e : ins x (z :: zs) = z :: ins x zs := by simp [ins, h1, hxz]
      obtain ⟨h3, h4⟩ := ih hl.2 hxzs
      rw [e]
      refine ⟨List.nodup_cons.2 ⟨?_, h3⟩, by simp [h4]⟩
      intro hz
      rcases mem_ins.1 hz with h | h
      · exact hxz h.symm
      · exact hl.1 h

theorem mem_addOrd {acc : List Nat} {x y : Nat} (h : y ∈ addOrd acc x) : y ∈ acc ∨ y = x := by
  unfold addOrd at h
  split at h
  · exact Or.inl h
  · simpa using h

/-- Every entry of the record after `set` is the new one or was there. -/
theorem Record.mem_set {h : Nat} {v : List Nat} {e : Nat × List Nat} (r : Record) :
    e ∈ r.set h v → e = (h, v) ∨ e ∈ r := by
  induction r with
  | nil =>
    intro he
    simp only [Record.set, List.mem_cons, List.not_mem_nil, or_false] at he
    exact Or.inl he
  | cons kw rest ih =>
    obtain ⟨k, w⟩ := kw
    intro he
    by_cases h1 : h < k
    · have hset : Record.set ((k, w) :: rest) h v = (h, v) :: (k, w) :: rest := by
        simp [Record.set, h1]
      rw [hset] at he
      simpa only [List.mem_cons] using he
    · by_cases h2 : h = k
      · have hset : Record.set ((k, w) :: rest) h v = (h, v) :: rest := by
          simp [Record.set, h2]
        rw [hset, List.mem_cons] at he
        rcases he with he | he
        · exact Or.inl he
        · exact Or.inr (List.mem_cons_of_mem _ he)
      · have hset : Record.set ((k, w) :: rest) h v = (k, w) :: Record.set rest h v := by
          simp [Record.set, h1, h2]
        rw [hset, List.mem_cons] at he
        rcases he with he | he
        · exact Or.inr (by simp [he])
        · rcases ih he with he | he
          · exact Or.inl he
          · exact Or.inr (List.mem_cons_of_mem _ he)

/-! ## What a well-formed chart guarantees -/

namespace Chart

variable (c : Chart)

theorem targetList_lt {l : List Nat} (h : c.targetList l = true) {x : Nat} (hx : x ∈ l) :
    x < c.size := by
  unfold targetList at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1 x hx

theorem initial_lt (hwf : c.WF) {x : Nat} (hx : x ∈ c.initial) : x < c.size := by
  have h := hwf.1
  unfold chartOk at h
  simp only [Bool.and_eq_true] at h
  exact c.targetList_lt h.1.1.2 hx

theorem treeOk_of (hwf : c.WF) {s : Nat} (hs : s < c.size) : c.treeOk s = true :=
  (hwf.2.1 s hs).1

theorem kindOk_of (hwf : c.WF) {s : Nat} (hs : s < c.size) : c.kindOk s = true :=
  (hwf.2.1 s hs).2.1

theorem child_facts (hwf : c.WF) {s x : Nat} (hs : s < c.size)
    (hx : x ∈ (c.st s).children) : s < x ∧ x < c.size ∧ c.parent x = some s := by
  have h := c.treeOk_of hwf hs
  unfold treeOk at h
  simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.1.1.2 x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem trans_facts (hwf : c.WF) {s t : Nat} (hs : s < c.size)
    (ht : t ∈ (c.st s).transitions) : t < c.tsize ∧ (c.tr t).source = s := by
  have h := c.treeOk_of hwf hs
  unfold treeOk at h
  simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.2 t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

theorem parent_facts (hwf : c.WF) {s p : Nat} (hs : s < c.size) (hp : c.parent s = some p) :
    p < s ∧ c.isHistory p = false ∧ s ∈ (c.st p).children := by
  have h := c.treeOk_of hwf hs
  unfold treeOk at h
  simp only [Bool.and_eq_true] at h
  have hm := h.1.1.1.1
  have hp' : (c.st s).parent = some p := hp
  simp only [hp', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem] at hm
  exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2⟩

theorem transition_target_lt (hwf : c.WF) {t x : Nat} (ht : t < c.tsize)
    (hx : x ∈ (c.tr t).targets) : x < c.size := by
  have h := hwf.2.2 t ht
  unfold transitionOk at h
  simp only [Bool.and_eq_true] at h
  exact c.targetList_lt h.2 hx

theorem kind_of_isCompound {s : Nat} (h : c.isCompound s = true) :
    (c.st s).kind = .compound := by
  simpa [isCompound, kind] using h

theorem compound_initial (hwf : c.WF) {s : Nat} (hs : s < c.size)
    (hc : c.isCompound s = true) : c.targetList (c.st s).initial = true := by
  have h := c.kindOk_of hwf hs
  unfold kindOk at h
  simp only [c.kind_of_isCompound hc, Bool.and_eq_true] at h
  exact h.1.1.2

theorem mem_children_of_mem_childStates {s x : Nat} (h : x ∈ c.childStates s) :
    x ∈ (c.st s).children :=
  (List.mem_filter.1 h).1

/-- The parent of a state that is not a parallel state is a compound state. -/
theorem parent_compound (hwf : c.WF) {h p : Nat} (hh : h < c.size) (hp : c.parent h = some p)
    (hnp : c.isParallel p = false) : c.isCompound p = true := by
  obtain ⟨hph, hnh, hmem⟩ := c.parent_facts hwf hh hp
  have hps : p < c.size := by omega
  have hk := c.kindOk_of hwf hps
  unfold kindOk at hk
  cases hkind : (c.st p).kind with
  | atomic =>
    simp only [hkind, Bool.and_eq_true, List.isEmpty_iff] at hk
    rw [hk.1.1.1] at hmem
    simp at hmem
  | compound => simp [isCompound, kind, hkind]
  | parallel => simp [isParallel, kind, hkind] at hnp
  | final =>
    simp only [hkind, Bool.and_eq_true, List.isEmpty_iff] at hk
    rw [hk.1.1.1.1.1] at hmem
    simp at hmem
  | history k => simp [isHistory, kind, hkind] at hnh

theorem written_lt (hwf : c.WF) {h x : Nat} (hh : h < c.size) (hx : x ∈ c.writtenTargets h) :
    x < c.size := by
  unfold writtenTargets at hx
  split at hx
  · rename_i ts rs hd
    have hk := c.kindOk_of hwf hh
    unfold kindOk at hk
    cases hkind : (c.st h).kind with
    | atomic => simp [hkind, hd] at hk
    | compound => simp [hkind, hd] at hk
    | parallel => simp [hkind, hd] at hk
    | final => simp [hkind, hd] at hk
    | history k =>
      cases hpar : (c.st h).parent with
      | none => simp [hkind, hpar, hd] at hk
      | some p =>
        simp only [hkind, hpar, hd, Bool.and_eq_true] at hk
        exact c.targetList_lt hk.2.1.2 hx
  · simp at hx

theorem substitution_lt (hwf : c.WF) {s x : Nat} (hs : s < c.size)
    (hx : c.substitution s = some x) : x < c.size := by
  unfold substitution at hx
  split at hx
  · unfold firstChild at hx
    have hm : x ∈ c.childStates s := List.mem_of_mem_head? hx
    exact (c.child_facts hwf hs (c.mem_children_of_mem_childStates hm)).2.1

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

theorem ancestors_inClosure_aux : ∀ n s, s < n → c.InClosure s →
    ∀ a, a ∈ c.ancestors s → c.InClosure a
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, s, hn, hs => by
    intro a ha
    rw [Chart.ancestors] at ha
    split at ha
    · rename_i p hp
      split at ha
      · rename_i hlt
        have hpc : c.InClosure p := .parent hs hp
        rcases List.mem_cons.1 ha with ha | ha
        · exact ha ▸ hpc
        · exact ancestors_inClosure_aux n p (by omega) hpc a ha
      · simp at ha
    · simp at ha

/-- Every ancestor of a state in the closure is in it (clause 5). -/
theorem ancestors_inClosure {s a : Nat} (hs : c.InClosure s) (ha : a ∈ c.ancestors s) :
    c.InClosure a :=
  c.ancestors_inClosure_aux (s + 1) s (Nat.lt_succ_self s) hs a ha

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
