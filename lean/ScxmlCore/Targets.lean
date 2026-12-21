import ScxmlCore.Legal

/-!
# Records and effective targets

What the history record holds once a run has recorded from legal
configurations (`Chart.RecordGood`), and what the effective targets of a
list the chart writes are under such a record: states of the chart that are
not history states, none of them empty where the list is not, and, when the
chart is `Chart.HistorySeparated` and the records of the nested parents the
list names agree (`Chart.Agree`), apart from each other. The run keeps that
agreement while the outer parent is not active (`Chart.NestInv`).
-/

namespace ScxmlCore

theorem Record.get?_set (r : Record) (h k : Nat) (v : List Nat) :
    (r.set h v).get? k = if k = h then some v else r.get? k := by
  fun_induction Record.set r h v <;> simp_all [Record.get?, List.find?] <;> grind

theorem mem_foldl_addOrd {y : Nat} :
    ∀ (l acc : List Nat), y ∈ l.foldl addOrd acc ↔ y ∈ acc ∨ y ∈ l
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, mem_foldl_addOrd l]
    unfold addOrd
    split <;> simp_all <;> grind

theorem foldl_addOrd_nodup' : ∀ (l acc : List Nat), acc.Nodup → (l.foldl addOrd acc).Nodup
  | [], _, h => h
  | x :: l, _, h => foldl_addOrd_nodup' l _ (addOrd_nodup h x)

namespace Chart

variable (c : Chart)

/-! ## Legal configurations -/

theorem Legal.ancestor {c : Chart} {cfg : List Nat} (h : c.Legal cfg) {x a : Nat}
    (hx : x ∈ cfg) (ha : a ∈ c.ancestors x) : a ∈ cfg :=
  c.mem_ancestors_induction (· ∈ cfg) hx (fun y p hy hp _ => h.parent y hy p hp) ha

theorem Legal.under {c : Chart} {cfg : List Nat} (h : c.Legal cfg) {x a : Nat}
    (hx : x ∈ cfg) (ha : c.Under x a) : a ∈ cfg := by
  rcases ha with rfl | ha
  · exact hx
  · exact h.ancestor hx (c.isDescendant_iff.1 ha)

/-- Two distinct atomic states of a legal configuration are apart. -/
theorem Legal.apart_atomic {c : Chart} (hwf : c.WF) {cfg : List Nat} (h : c.Legal cfg)
    {x y : Nat} (hx : x ∈ cfg) (hy : y ∈ cfg) (hxa : c.isAtomic x = true)
    (hya : c.isAtomic y = true) (hne : x ≠ y) : c.Apart x y := by
  have nd1 := c.not_desc_of_atomic hwf (x := x) hya
  have nd2 := c.not_desc_of_atomic hwf (x := y) hxa
  refine ⟨nd1, nd2, ?_⟩
  cases hn : c.nearestCommon x y with
  | none =>
    -- No common ancestor: two top-level states would be active.
    obtain ⟨t1, ht1, ht1l, hu1⟩ := c.exists_top hwf x (h.states x hx).1
    obtain ⟨t2, ht2, ht2l, hu2⟩ := c.exists_top hwf y (h.states y hy).1
    obtain ⟨t, -, -, hu⟩ := h.root
    have e1 := hu t1 (c.mem_topLevel_iff.2 ⟨ht1l, ht1⟩) (h.under hx hu1)
    have e2 := hu t2 (c.mem_topLevel_iff.2 ⟨ht2l, ht2⟩) (h.under hy hu2)
    rw [e1] at hu1
    rw [e2] at hu2
    rcases hu1 with rfl | hu1
    · rcases hu2 with rfl | hu2
      · exact absurd rfl hne
      · simp [hu2] at nd2
    · rcases hu2 with rfl | hu2
      · simp [hu1] at nd1
      · exact absurd (c.isDescendant_iff.1 hu2)
          (c.nearestCommon_none hn t (c.isDescendant_iff.1 hu1))
  | some n =>
    obtain ⟨hnx, hny, hmax⟩ := c.nearestCommon_spec hn
    have hnc : n ∈ cfg := h.ancestor hx hnx
    obtain ⟨cx, hcx, hux⟩ := c.exists_child_toward (c.isDescendant_iff.2 hnx)
    obtain ⟨cy, hcy, huy⟩ := c.exists_child_toward (c.isDescendant_iff.2 hny)
    have hne' : cx ≠ cy := by
      rintro rfl
      rcases hux with rfl | hux
      · simp [huy.elim (fun e => absurd e.symm hne) id] at nd2
      · rcases huy with rfl | huy
        · simp [hux] at nd1
        · have := hmax cx (c.isDescendant_iff.1 hux) (c.isDescendant_iff.1 huy)
          have := c.parent_lt hwf hcx
          omega
    rcases c.compound_or_parallel_of_child hwf hcx with hc | hp
    · obtain ⟨z, -, -, hz⟩ := h.compound n hnc hc
      have hcxs : cx ∈ c.childStates n :=
        (c.mem_childStates_iff hwf).2 ⟨hcx, (h.states cx (h.under hx hux)).2⟩
      have hcys : cy ∈ c.childStates n :=
        (c.mem_childStates_iff hwf).2 ⟨hcy, (h.states cy (h.under hy huy)).2⟩
      exact absurd ((hz cx hcxs (h.under hx hux)).trans (hz cy hcys (h.under hy huy)).symm) hne'
    · simp [commonParallel, hn, hp]

/-! ## The history record -/

/-- A history record written from legal configurations. For each history
state it restores states of the chart, none a history state, below the
history state's parent and apart from each other. Two history states of one
parent and one kind restore the same states, since every exit of the parent
records both from one configuration. What a history state restores is its
record of a legal configuration that holds its parent. -/
structure RecordGood (r : Record) : Prop where
  held : ∀ h v, r.restores h = some v → c.isHistory h = true ∧ ∃ p, c.parent h = some p ∧
    ∀ x ∈ v, x < c.size ∧ c.isHistory x = false ∧ c.isDescendant x p = true
  compat : ∀ h v, r.restores h = some v → c.Compatible v
  coherent : ∀ h1 h2, c.isHistory h1 = true → c.isHistory h2 = true →
    c.parent h1 = c.parent h2 → c.kind h1 = c.kind h2 → r.restores h1 = r.restores h2
  fromCfg : ∀ h v, r.restores h = some v → ∃ cfg p, c.Legal cfg ∧ c.parent h = some p ∧
    p ∈ cfg ∧ v = c.recordOf cfg p h

theorem recordGood_nil : c.RecordGood [] :=
  ⟨by simp [Record.restores, Record.get?], by simp [Record.restores, Record.get?],
    by simp [Record.restores, Record.get?], by simp [Record.restores, Record.get?]⟩

/-- The history children of `s`, which record when `s` is exited. -/
abbrev histChildren (s : Nat) : List Nat := (c.st s).children.filter c.isHistory

theorem mem_histChildren (hwf : c.WF) {s h : Nat} :
    h ∈ c.histChildren s ↔ c.isHistory h = true ∧ c.parent h = some s := by
  simp only [List.mem_filter]
  constructor
  · rintro ⟨hm, hh⟩
    have hs : s < c.size := by
      by_cases hs : s < c.size
      · exact hs
      · simp [c.children_of_not_lt hs] at hm
    exact ⟨hh, (c.child_facts hwf hs hm).2.2⟩
  · rintro ⟨hh, hp⟩
    exact ⟨(c.parent_facts hwf (c.lt_size_of_parent hp) hp).2.2, hh⟩

theorem recordExits_get? (hwf : c.WF) (cfg : List Nat) (k : Nat) :
    ∀ (order : List Nat) (r : Record), (c.recordExits cfg r order).get? k =
      if c.isHistory k = true ∧ ∃ p, c.parent k = some p ∧ p ∈ order then
        (c.parent k).map (fun p => c.recordOf cfg p k)
      else r.get? k
  | [], r => by simp [recordExits]
  | s :: order, r => by
    have inner : ∀ (l : List Nat) (r : Record), (l.foldl (fun r h =>
        Record.set r h (c.recordOf cfg s h)) r).get? k =
          if k ∈ l then some (c.recordOf cfg s k) else r.get? k := by
      intro l
      induction l with
      | nil => simp
      | cons h l ih =>
        intro r
        rw [List.foldl_cons, ih, Record.get?_set]
        by_cases hk : k ∈ l <;> by_cases e : k = h <;> simp_all
    have step := recordExits_get? hwf cfg k order
      ((c.histChildren s).foldl (fun r h => Record.set r h (c.recordOf cfg s h)) r)
    unfold recordExits at step ⊢
    rw [List.foldl_cons, step, inner]
    simp only [c.mem_histChildren hwf]
    by_cases hh : c.isHistory k = true <;> cases hp : c.parent k <;> simp_all <;> grind

theorem restores_eq (r : Record) (h : Nat) :
    r.restores h = match r.get? h with
      | some (x :: xs) => some (x :: xs)
      | _ => none := rfl

theorem restores_some {r : Record} {h : Nat} {v : List Nat} (he : r.restores h = some v) :
    r.get? h = some v ∧ v ≠ [] := by
  rw [restores_eq] at he
  split at he
  · cases he
    exact ⟨‹_›, by simp⟩
  · simp at he

theorem mem_recordOf_iff {cfg : List Nat} {s h x : Nat} :
    x ∈ c.recordOf cfg s h ↔ x ∈ cfg ∧
      (if c.kind h = .history .deep then c.isAtomic x = true ∧ c.isDescendant x s = true
       else c.parent x = some s) := by
  unfold recordOf
  split <;> simp_all

/-- What the exits record from a legal configuration keeps the record good. -/
theorem recordExits_good (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {r : Record}
    (hr : c.RecordGood r) {order : List Nat} (hord : ∀ s ∈ order, s ∈ cfg) :
    c.RecordGood (c.recordExits cfg r order) := by
  have key : ∀ h, (c.recordExits cfg r order).restores h =
      if c.isHistory h = true ∧ ∃ p, c.parent h = some p ∧ p ∈ order then
        (match (c.parent h).map (fun p => c.recordOf cfg p h) with
          | some (x :: xs) => some (x :: xs)
          | _ => none)
      else r.restores h := by
    intro h
    rw [restores_eq, c.recordExits_get? hwf cfg h order r]
    by_cases hc : c.isHistory h = true ∧ ∃ p, c.parent h = some p ∧ p ∈ order
    · simp only [hc, and_self, ite_true]
    · simp only [hc, ite_false]
      rfl
  -- The facts about one fresh record.
  have fresh : ∀ h p v, c.isHistory h = true → c.parent h = some p → p ∈ order →
      c.recordOf cfg p h = v → v ≠ [] →
      (∀ x ∈ v, x < c.size ∧ c.isHistory x = false ∧ c.isDescendant x p = true) ∧
      c.Compatible v := by
    intro h p v hh hp hpo hv _
    subst hv
    have hpc := hord p hpo
    refine ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
    · rw [c.mem_recordOf_iff] at hx
      refine ⟨(hcfg.states x hx.1).1, (hcfg.states x hx.1).2, ?_⟩
      split at hx
      · exact hx.2.2
      · exact c.isDescendant_of_parent hwf hx.2
    · rw [c.mem_recordOf_iff] at hx hy
      split at hx
      · simp_all only [ite_true]
        exact hcfg.apart_atomic hwf hx.1 hy.1 hx.2.1 hy.2.1 hne
      · rename_i hk
        simp only [hk, ite_false] at hy
        rcases c.compound_or_parallel_of_child hwf hp with hc | hpar
        · obtain ⟨z, -, -, hz⟩ := hcfg.compound p hpc hc
          have hxs := (c.mem_childStates_iff hwf).2 ⟨hx.2, (hcfg.states x hx.1).2⟩
          have hys := (c.mem_childStates_iff hwf).2 ⟨hy.2, (hcfg.states y hy.1).2⟩
          exact absurd ((hz x hxs hx.1).trans (hz y hys hy.1).symm) hne
        · exact c.apart_children hwf hpar hx.2 hy.2 hne
  refine ⟨fun h v he => ?_, fun h v he => ?_, fun h1 h2 hh1 hh2 hp hk => ?_,
    fun h v he => ?_⟩
  · rw [key] at he
    split at he
    · rename_i hc
      obtain ⟨hh, p, hp, hpo⟩ := hc
      rw [hp] at he
      simp only [Option.map_some] at he
      split at he
      · rename_i x xs hv
        cases he
        exact ⟨hh, p, hp, (fresh h p _ hh hp hpo (Option.some.inj hv) (by simp)).1⟩
      · simp at he
    · exact hr.held h v he
  · rw [key] at he
    split at he
    · rename_i hc
      obtain ⟨hh, p, hp, hpo⟩ := hc
      rw [hp] at he
      simp only [Option.map_some] at he
      split at he
      · rename_i x xs hv
        cases he
        exact (fresh h p _ hh hp hpo (Option.some.inj hv) (by simp)).2
      · simp at he
    · exact hr.compat h v he
  · rw [key, key]
    have hrec : ∀ p, c.recordOf cfg p h1 = c.recordOf cfg p h2 := by
      intro p; unfold recordOf; rw [hk]
    by_cases hc : ∃ p, c.parent h1 = some p ∧ p ∈ order
    · have hc2 : ∃ p, c.parent h2 = some p ∧ p ∈ order := hp ▸ hc
      simp only [hh1, hh2, hc, true_and, ite_true, ← hp, hrec]
    · have hc2 : ¬∃ p, c.parent h2 = some p ∧ p ∈ order := hp ▸ hc
      simp only [hh1, hh2, hc, hc2, and_false, ite_false]
      exact hr.coherent h1 h2 hh1 hh2 hp hk
  · rw [key] at he
    split at he
    · rename_i hc
      obtain ⟨-, p, hp, hpo⟩ := hc
      rw [hp] at he
      simp only [Option.map_some] at he
      split at he
      · rename_i x xs hv
        cases he
        exact ⟨cfg, p, hcfg, hp, hord p hpo, (Option.some.inj hv).symm⟩
      · simp at he
    · exact hr.fromCfg h v he

/-- A state `forcedAux` puts below `p` is in every legal configuration that
holds `p`. -/
theorem forcedAux_mem (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {p : Nat}
    (hp : p ∈ cfg) : ∀ (n x : Nat), c.isHistory x = false → c.forcedAux n p x = true →
      x ∈ cfg ∧ c.isDescendant x p = true
  | 0, _, _, h => by simp [forcedAux] at h
  | n + 1, x, hxh, h => by
    unfold forcedAux at h
    split at h
    · simp at h
    · rename_i q hq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨hkind, hup⟩ := h
      have hqh : c.isHistory q = false := (c.parent_facts hwf (c.lt_size_of_parent hq) hq).2.1
      have hqc : q ∈ cfg ∧ c.Under q p := by
        rcases hup with e | hup
        · subst e
          exact ⟨hp, Or.inl rfl⟩
        · obtain ⟨h1, h2⟩ := forcedAux_mem hwf hcfg hp n q hqh hup
          exact ⟨h1, Or.inr h2⟩
      have hxs : x ∈ c.childStates q := (c.mem_childStates_iff hwf).2 ⟨hq, hxh⟩
      refine ⟨?_, c.desc_of_desc_under (c.isDescendant_of_parent hwf hq) hqc.2⟩
      rcases hkind with hpar | hone
      · exact hcfg.parallel q hqc.1 hpar x hxs
      · rcases c.compound_or_parallel_of_child hwf hq with hc | hpar
        · obtain ⟨y, hy, hyc, -⟩ := hcfg.compound q hqc.1 hc
          rw [hone] at hy
          rw [List.mem_singleton.1 hy] at hyc
          exact hyc
        · exact hcfg.parallel q hqc.1 hpar x hxs

/-- A state `forced` below `p` is in every legal configuration that holds
`p`. -/
theorem forced_mem (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {p x : Nat}
    (hp : p ∈ cfg) (hxh : c.isHistory x = false) (h : c.forced p x = true) :
    x ∈ cfg ∧ c.isDescendant x p = true :=
  c.forcedAux_mem hwf hcfg hp c.size x hxh h

theorem beside_kinds {a b : Nat} (h : c.beside a b = true) :
    c.isHistory a = true ∧ c.isHistory b = false := by
  simp only [beside, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1

/-! ## The records of nested parents -/

theorem forcedAux_desc (hwf : c.WF) {p : Nat} :
    ∀ (n x : Nat), c.forcedAux n p x = true → c.isDescendant x p = true
  | 0, _, h => by simp [forcedAux] at h
  | n + 1, x, h => by
    simp only [forcedAux] at h
    cases hq : c.parent x with
    | none => simp [hq] at h
    | some q =>
      simp only [hq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h.2 with e | h2
      · subst e
        exact c.isDescendant_of_parent hwf hq
      · exact c.isDescendant_trans (c.isDescendant_of_parent hwf hq) (forcedAux_desc hwf n q h2)

theorem forced_desc (hwf : c.WF) {p x : Nat} (h : c.forced p x = true) :
    c.isDescendant x p = true :=
  c.forcedAux_desc hwf c.size x h

/-- An active compound or parallel state has an active child. -/
theorem exists_child_in (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {s : Nat}
    (hs : s ∈ cfg) (hk : c.isCompound s = true ∨ c.isParallel s = true) :
    ∃ y ∈ c.childStates s, y ∈ cfg := by
  rcases hk with hc | hp
  · obtain ⟨y, hy, hyc, -⟩ := hcfg.compound s hs hc
    exact ⟨y, hy, hyc⟩
  · obtain ⟨y, hy⟩ :=
      List.exists_mem_of_ne_nil _ (c.childStates_ne_nil hwf (hcfg.states s hs).1 (Or.inr hp))
    exact ⟨y, hy, hcfg.parallel s hs hp y hy⟩

/-- Below an active state that is not atomic lies an active atomic state. -/
theorem exists_atomic_below (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) (s : Nat)
    (hs : s ∈ cfg) (hna : c.isAtomic s = false) :
    ∃ x ∈ cfg, c.isAtomic x = true ∧ c.isDescendant x s = true := by
  have hk : c.isCompound s = true ∨ c.isParallel s = true := by
    rcases c.kind_cases s with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · simp [h1] at hna
    · exact Or.inl h1
    · exact Or.inr h1
    · simp [(hcfg.states s hs).2] at h1
  obtain ⟨y, hy, hyc⟩ := c.exists_child_in hwf hcfg hs hk
  have hdesc := c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hy).1
  cases hya : c.isAtomic y
  · have h1 := c.lt_of_isDescendant hdesc
    have h2 := (hcfg.states y hyc).1
    obtain ⟨x, hx, hxa, hxd⟩ := exists_atomic_below hwf hcfg y hyc hya
    exact ⟨x, hx, hxa, c.isDescendant_trans hxd hdesc⟩
  · exact ⟨y, hyc, hya, hdesc⟩
termination_by c.size - s

/-- The record a history state of an active state takes is not empty. -/
theorem recordOf_ne_nil (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {p h : Nat}
    (hp : p ∈ cfg) (hph : c.parent h = some p) : c.recordOf cfg p h ≠ [] := by
  have hk := c.compound_or_parallel_of_child hwf hph
  have hna : c.isAtomic p = false := by
    rcases c.kind_cases p with ⟨-, h2, h3, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · simp [h2, h3] at hk
    · exact h2
    · exact h2
    · exact h2
  by_cases hd : c.kind h = .history .deep
  · obtain ⟨x, hx, hxa, hxd⟩ := c.exists_atomic_below hwf hcfg p hp hna
    refine List.ne_nil_of_mem (a := x) ((c.mem_recordOf_iff).2 ⟨hx, ?_⟩)
    simp [hd, hxa, hxd]
  · obtain ⟨y, hy, hyc⟩ := c.exists_child_in hwf hcfg hp hk
    refine List.ne_nil_of_mem (a := y) ((c.mem_recordOf_iff).2 ⟨hyc, ?_⟩)
    simp [hd, ((c.mem_childStates_iff hwf).1 hy).1]

theorem recordExits_restores (hwf : c.WF) (cfg : List Nat) (r : Record) (order : List Nat)
    (k : Nat) : (c.recordExits cfg r order).restores k =
      if c.isHistory k = true ∧ ∃ p, c.parent k = some p ∧ p ∈ order then
        (match (c.parent k).map (fun p => c.recordOf cfg p k) with
          | some (x :: xs) => some (x :: xs)
          | _ => none)
      else r.restores k := by
  rw [restores_eq, c.recordExits_get? hwf cfg k order r]
  by_cases hc : c.isHistory k = true ∧ ∃ p, c.parent k = some p ∧ p ∈ order
  · simp only [hc, and_self, ite_true]
  · simp only [hc, ite_false]
    rfl

theorem recordExits_fresh (hwf : c.WF) {cfg : List Nat} {r : Record} {order : List Nat}
    {k p : Nat} (hk : c.isHistory k = true) (hp : c.parent k = some p) (hpo : p ∈ order)
    (hne : c.recordOf cfg p k ≠ []) :
    (c.recordExits cfg r order).restores k = some (c.recordOf cfg p k) := by
  have hc : c.isHistory k = true ∧ ∃ p, c.parent k = some p ∧ p ∈ order := ⟨hk, p, hp, hpo⟩
  rw [c.recordExits_restores hwf, ite_eq_left hc, hp]
  simp only [Option.map_some]
  cases hv : c.recordOf cfg p k with
  | nil => exact absurd hv hne
  | cons x xs => rfl

theorem recordExits_same (hwf : c.WF) {cfg : List Nat} {r : Record} {order : List Nat}
    {k : Nat} (hn : ∀ p, c.parent k = some p → p ∉ order) :
    (c.recordExits cfg r order).restores k = r.restores k := by
  have hc : ¬(c.isHistory k = true ∧ ∃ p, c.parent k = some p ∧ p ∈ order) :=
    fun ⟨_, p, hp, hpo⟩ => hn p hp hpo
  rw [c.recordExits_restores hwf, ite_eq_right hc]

/-- History states `a` of `p` and `b` of `q`, with `q` below `p` in every
legal configuration that holds `p`. -/
def Nested (a b p q : Nat) : Prop :=
  c.isHistory a = true ∧ c.isHistory b = true ∧ c.parent a = some p ∧
    c.parent b = some q ∧ c.forced p q = true

/-- The records of two history states agree: neither restores, or both
restore their records of one legal configuration that holds the parent of
the first. -/
def Agree (r : Record) (a b : Nat) : Prop :=
  (r.restores a = none ∧ r.restores b = none) ∨
  ∃ cfg p q, c.Legal cfg ∧ c.parent a = some p ∧ c.parent b = some q ∧ p ∈ cfg ∧
    r.restores a = some (c.recordOf cfg p a) ∧ r.restores b = some (c.recordOf cfg q b)

theorem agree_nil (a b : Nat) : c.Agree [] a b :=
  Or.inl ⟨by simp [Record.restores, Record.get?], by simp [Record.restores, Record.get?]⟩

/-- While the outer parent is not active, the records of nested parents
agree: every exit of the outer parent records both from one configuration,
and the inner one is exited only while the outer one is active. -/
def NestInv (cfg : List Nat) (r : Record) : Prop :=
  ∀ a b p q, c.Nested a b p q → p ∉ cfg → c.Agree r a b

theorem nestInv_nil (cfg : List Nat) : c.NestInv cfg [] :=
  fun a b _ _ _ _ => c.agree_nil a b

theorem NestInv.mono {c : Chart} {cfg cfg' : List Nat} {r : Record} (h : c.NestInv cfg r)
    (hs : ∀ x ∈ cfg, x ∈ cfg') : c.NestInv cfg' r :=
  fun a b p q hn hp => h a b p q hn fun hp' => hp (hs p hp')

/-- The exits of states that are active and closed downward keep the
records of nested parents agreeing. -/
theorem nestInv_exits (hwf : c.WF) {cfg cfg1 : List Nat} (hcfg : c.Legal cfg) {r : Record}
    (hinv : c.NestInv cfg r) {order : List Nat} (hord : ∀ s ∈ order, s ∈ cfg)
    (hdown : ∀ s ∈ order, ∀ x ∈ cfg, c.isDescendant x s = true → x ∈ order)
    (hcfg1 : ∀ x, x ∈ cfg1 ↔ x ∈ cfg ∧ x ∉ order) :
    c.NestInv cfg1 (c.recordExits cfg r order) := by
  intro a b p q hn hp1
  obtain ⟨hha, hhb, hpa, hqb, hf⟩ := hn
  have hqh : c.isHistory q = false := (c.parent_facts hwf (c.lt_size_of_parent hqb) hqb).2.1
  by_cases hpo : p ∈ order
  · have hpc := hord p hpo
    obtain ⟨hqc, hqp⟩ := c.forced_mem hwf hcfg hpc hqh hf
    have hqo := hdown p hpo q hqc hqp
    exact Or.inr ⟨cfg, p, q, hcfg, hpa, hqb, hpc,
      c.recordExits_fresh hwf hha hpa hpo (c.recordOf_ne_nil hwf hcfg hpc hpa),
      c.recordExits_fresh hwf hhb hqb hqo (c.recordOf_ne_nil hwf hcfg hqc hqb)⟩
  · have hpc : p ∉ cfg := fun h => hp1 ((hcfg1 p).2 ⟨h, hpo⟩)
    have hqc : q ∉ cfg := fun h => hpc (hcfg.under h (Or.inr (c.forced_desc hwf hf)))
    have hqo : q ∉ order := fun h => hqc (hord q h)
    have hold := hinv a b p q ⟨hha, hhb, hpa, hqb, hf⟩ hpc
    unfold Agree at hold ⊢
    have sa : ∀ p', c.parent a = some p' → p' ∉ order := fun p' hp' => by
      rw [hpa] at hp'
      cases hp'
      exact hpo
    have sb : ∀ q', c.parent b = some q' → q' ∉ order := fun q' hq' => by
      rw [hqb] at hq'
      cases hq'
      exact hqo
    rw [c.recordExits_same hwf (cfg := cfg) (r := r) sa,
      c.recordExits_same hwf (cfg := cfg) (r := r) sb]
    exact hold

/-- The records of nested parents agree when the outer one lies inside the
domain `d`, whose inside the exits left inactive. -/
def NestBelow (r : Record) (d : Dom) : Prop :=
  ∀ a b p q, c.Nested a b p q → c.inside p d = true → c.Agree r a b

theorem nestBelow_nil (d : Dom) : c.NestBelow [] d :=
  fun a b _ _ _ _ => c.agree_nil a b

theorem nestPair_nested {a b : Nat} (h : c.nestPair a b = true) : ∃ p q, c.Nested a b p q := by
  simp only [nestPair, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hha, hhb⟩, -⟩, hpq⟩, -⟩, -⟩, -⟩ := h
  cases hpa : c.parent a with
  | none => simp [hpa] at hpq
  | some p =>
    cases hpb : c.parent b with
    | none => simp [hpa, hpb] at hpq
    | some q =>
      simp only [hpa, hpb, Bool.and_eq_true] at hpq
      exact ⟨p, q, hha, hhb, hpa, hpb, hpq.1⟩

/-! ## Lists of targets -/

/-- A list of targets as the chart writes them, in range, every two of its
states, in the order written, a `specPair` and a `separatedPair`. -/
def GoodList (l : List Nat) : Prop :=
  (∀ x ∈ l, x < c.size) ∧
    l.Pairwise (fun a b => c.specPair a b = true ∧ c.separatedPair a b = true)

/-- A list of targets as an entry reads it with the record `r`, in range,
every two of its states, in the order written, a `specPair` and a
`separatedPair`, or history states of nested parents whose records agree. -/
def GoodListR (r : Record) (l : List Nat) : Prop :=
  (∀ x ∈ l, x < c.size) ∧
    l.Pairwise (fun a b => c.specPair a b = true ∧ (c.separatedPair a b = true ∨
      (c.nestPair a b = true ∧ c.Agree r a b) ∨ (c.nestPair b a = true ∧ c.Agree r b a)))

theorem goodListR_of_good {l : List Nat} (h : c.GoodList l) (r : Record) : c.GoodListR r l :=
  ⟨h.1, h.2.imp fun h' => ⟨h'.1, Or.inl h'.2⟩⟩

theorem spec_pairwise :
    ∀ {l : List Nat}, c.spec l = true → l.Pairwise (fun a b => c.specPair a b = true)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    simp only [spec, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, spec_pairwise h.2⟩

theorem separated_pairwise : ∀ {l : List Nat}, c.separated l = true →
    l.Pairwise (fun a b => c.separatedPair a b = true)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    simp only [separated, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, separated_pairwise h.2⟩

theorem goodList_of (hl : c.targetList l = true) (hs : c.separated l = true) : c.GoodList l := by
  refine ⟨fun x hx => c.targetList_lt hl hx, ?_⟩
  simp only [targetList, Bool.and_eq_true] at hl
  exact (c.spec_pairwise hl.2).imp₂ (fun _ _ h1 h2 => ⟨h1, h2⟩) (c.separated_pairwise hs)

/-- A target list whose pairs `R` judges, where `R` admits only separated
pairs and nested pairs whose records agree, is a good list for `r`. -/
theorem goodListR_of {r : Record} {l : List Nat} (hl : c.targetList l = true)
    (R : Nat → Nat → Bool)
    (hR : ∀ a ∈ l, ∀ b ∈ l, R a b = true → c.separatedPair a b = true ∨
      (c.nestPair a b = true ∧ c.Agree r a b) ∨ (c.nestPair b a = true ∧ c.Agree r b a))
    (hp : allPairs R l = true) : c.GoodListR r l := by
  refine ⟨fun x hx => c.targetList_lt hl hx, ?_⟩
  simp only [targetList, Bool.and_eq_true] at hl
  have h2 : l.Pairwise (fun a b => c.specPair a b = true ∧ R a b = true) :=
    (c.spec_pairwise hl.2).imp₂ (fun _ _ h1 h2 => ⟨h1, h2⟩) (allPairs_pairwise hp)
  exact h2.imp_of_mem fun {a b} ha hb h => ⟨h.1, hR a ha b hb h.2⟩

/-- The pairs of an initial list, when the records of nested parents whose
outer parent lies inside `d` agree and so do the parents of its states. -/
theorem initialPair_good {r : Record} {d : Dom} {l : List Nat} (hnb : c.NestBelow r d)
    (hin : ∀ x ∈ l, ∀ p, c.parent x = some p → c.inside p d = true) :
    ∀ a ∈ l, ∀ b ∈ l, c.initialPair a b = true → c.separatedPair a b = true ∨
      (c.nestPair a b = true ∧ c.Agree r a b) ∨ (c.nestPair b a = true ∧ c.Agree r b a) := by
  intro a ha b hb h
  simp only [initialPair, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · obtain ⟨p, q, hn⟩ := c.nestPair_nested h
    exact Or.inr (Or.inl ⟨h, hnb a b p q hn (hin a ha p hn.2.2.1)⟩)
  · obtain ⟨p, q, hn⟩ := c.nestPair_nested h
    exact Or.inr (Or.inr ⟨h, hnb b a p q hn (hin b hb p hn.2.2.1)⟩)

theorem increasing_pairwise : ∀ {l : List Nat}, increasing l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := increasing_pairwise h.2
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-- A list of distinct states, none a history state, every two apart, is a
good list. -/
theorem goodList_of_apart {l : List Nat} (hlt : ∀ x ∈ l, x < c.size)
    (hnh : ∀ x ∈ l, c.isHistory x = false) (hp : l.Pairwise (fun a b => a ≠ b ∧ c.Apart a b)) :
    c.GoodList l := by
  refine ⟨hlt, List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) hp⟩
  simp only [specPair, separatedPair, hnh a ha, hnh b hb, h.2.1, h.2.2.1, h.2.2.2,
    Bool.not_false, Bool.and_self, Bool.or_self, Bool.true_or, Bool.or_true]
  simpa using h.1

theorem hist_parent (hwf : c.WF) {h : Nat} (hl : h < c.size) (hh : c.isHistory h = true) :
    ∃ p, c.parent h = some p := by
  have hk := c.kindOk_of hwf hl
  unfold kindOk at hk
  dsimp only at hk
  unfold isHistory kind at hh
  cases hkind : (c.st h).kind with
  | history k =>
    rw [hkind] at hk
    cases hp : (c.st h).parent with
    | none => simp [hp] at hk
    | some p => exact ⟨p, hp⟩
  | _ => simp [hkind] at hh

/-- The default of a history state: not empty, in range, below its parent
and a good list; and when it is not written, it names no history state. -/
theorem historyDefault_facts (hwf : c.WF) (hsep : c.HistorySeparated) {h p : Nat}
    (hl : h < c.size) (hh : c.isHistory h = true) (hp : c.parent h = some p) :
    (c.historyDefault h).1 ≠ [] ∧ (∀ x ∈ (c.historyDefault h).1, c.isDescendant x p = true) ∧
      c.GoodList (c.historyDefault h).1 ∧
      ((∀ ts rs, (c.st h).historyDefault ≠ some (.written ts rs)) →
        ∀ x ∈ (c.historyDefault h).1, c.isHistory x = false) := by
  have hk := c.kindOk_of hwf hl
  have hp' : (c.st h).parent = some p := hp
  unfold kindOk at hk
  dsimp only at hk
  unfold isHistory kind at hh
  have hpl : p < c.size := Nat.lt_trans (c.parent_lt hwf hp) hl
  cases hkind : (c.st h).kind with
  | history k =>
    rw [hkind, hp'] at hk
    cases hd : (c.st h).historyDefault with
    | none => simp [hd] at hk
    | some d =>
      cases d with
      | written ts rs =>
        have hD : (c.historyDefault h).1 = ts := by simp [historyDefault, hd]
        rw [hD]
        simp only [hd, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
          List.all_eq_true] at hk
        obtain ⟨-, ⟨hne, htl⟩, hall⟩ := hk
        refine ⟨by simpa using hne, fun x hx => ?_, c.goodList_of htl
          (by have := (hsep.2.1 h hl).2; simpa [writtenTargets, hd] using this), fun hn => ?_⟩
        · have := hall x hx
          cases k with
          | shallow => exact c.isDescendant_of_parent hwf (by simpa using this)
          | deep => exact this
        · exact absurd rfl (hn ts rs)
      | parentsDefault =>
        have hD : (c.historyDefault h).1 = c.parentsDefault h := by simp [historyDefault, hd]
        rw [hD]
        have hcp := c.compound_or_parallel_of_child hwf hp
        have hcs := c.childStates_ne_nil hwf hpl hcp
        have hchild : ∀ x ∈ c.childStates p, c.isDescendant x p = true ∧ x < c.size ∧
            c.isHistory x = false := fun x hx => by
          obtain ⟨hxp, hxh⟩ := (c.mem_childStates_iff hwf).1 hx
          exact ⟨c.isDescendant_of_parent hwf hxp, c.lt_size_of_parent hxp, hxh⟩
        have hcsnd : (c.childStates p).Pairwise (· < ·) := by
          have := c.treeOk_of hwf hpl
          simp only [treeOk, Bool.and_eq_true] at this
          exact (increasing_pairwise this.1.1.2).sublist List.filter_sublist
        by_cases hpar : c.isParallel p = true
        · have hPD : c.parentsDefault h = c.childStates p := by
            simp [parentsDefault, hp, hpar]
          rw [hPD]
          refine ⟨hcs, fun x hx => (hchild x hx).1,
            c.goodList_of_apart (fun x hx => (hchild x hx).2.1) (fun x hx => (hchild x hx).2.2)
              (hcsnd.imp_of_mem fun {a b} ha hb hab => ⟨Nat.ne_of_lt hab,
                c.apart_children hwf hpar ((c.mem_childStates_iff hwf).1 ha).1
                  ((c.mem_childStates_iff hwf).1 hb).1 (Nat.ne_of_lt hab)⟩),
            fun _ x hx => (hchild x hx).2.2⟩
        · have hcomp : c.isCompound p = true := by simpa [hpar] using hcp
          have hpk := c.kindOk_of hwf hpl
          unfold kindOk at hpk
          dsimp only at hpk
          rw [c.kind_of_isCompound hcomp] at hpk
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hpk
          by_cases hany : (c.st p).initial.any c.isHistory = true
          · have hPD : c.parentsDefault h = (c.childStates p).take 1 := by
              simp [parentsDefault, hp, hpar, hany]
            rw [hPD]
            have htake : ∀ x ∈ (c.childStates p).take 1, x ∈ c.childStates p :=
              fun x hx => List.mem_of_mem_take hx
            refine ⟨by cases hc : c.childStates p <;> simp_all, fun x hx =>
                (hchild x (htake x hx)).1,
              c.goodList_of_apart (fun x hx => (hchild x (htake x hx)).2.1)
                (fun x hx => (hchild x (htake x hx)).2.2) ?_,
              fun _ x hx => (hchild x (htake x hx)).2.2⟩
            cases c.childStates p <;> simp
          · have hPD : c.parentsDefault h = (c.st p).initial := by
              simp [parentsDefault, hp, hpar, hany]
            rw [hPD]
            have hnh' : ∀ x ∈ (c.st p).initial, c.isHistory x = false := by
              simpa using hany
            refine ⟨by simpa using hpk.1.1.1.2, fun x hx => hpk.1.2 x hx,
              c.goodList_of hpk.1.1.2 ?_, fun _ => hnh'⟩
            have : ∀ l : List Nat, (∀ x ∈ l, c.isHistory x = false) → c.separated l = true := by
              intro l hl
              induction l with
              | nil => rfl
              | cons a l ih =>
                simp only [separated, Bool.and_eq_true, List.all_eq_true]
                exact ⟨fun b hb => by simp [separatedPair, hl a (by simp), hl b (by simp [hb])],
                  ih fun x hx => hl x (by simp [hx])⟩
            exact this _ hnh'
  | _ => simp [hkind] at hh

/-! ## Effective targets -/

/-- What `effTargetsAux` puts in for one state `s` of the list. -/
def effOne (r : Record) (fuel : Nat) (seen : List Nat) (s : Nat) : List Nat :=
  if c.isHistory s then
    if seen.contains s then []
    else match r.restores s with
      | some held => held
      | none => c.effTargetsAux r fuel (s :: seen) (c.historyDefault s).1
  else [s]

theorem mem_effTargetsAux {r : Record} {fuel : Nat} {seen ts : List Nat} {y : Nat} :
    y ∈ c.effTargetsAux r (fuel + 1) seen ts ↔ ∃ x ∈ ts, y ∈ c.effOne r fuel seen x := by
  rw [effTargetsAux, mem_foldl_union (Q := fun x y => y ∈ c.effOne r fuel seen x)
    (fun acc s => ?_)]
  · simp
  · unfold effOne
    split
    · split
      · simp
      · split <;> simp_all [mem_foldl_addOrd]
    · unfold addOrd
      split <;> simp_all

theorem effTargetsAux_nodup (r : Record) : ∀ (fuel : Nat) (seen ts : List Nat),
    (c.effTargetsAux r fuel seen ts).Nodup
  | 0, _, _ => by simp [effTargetsAux]
  | fuel + 1, seen, ts => by
    rw [effTargetsAux]
    refine foldl_inv List.Nodup List.nodup_nil fun acc s _ h => ?_
    split
    · split
      · exact h
      · split
        · exact foldl_addOrd_nodup' _ _ h
        · exact foldl_addOrd_nodup' _ _ h
    · exact addOrd_nodup h s

/-- A call of `effTargetsAux` as `effTargets` makes it, directly or through
the defaults it follows: the history states replaced on the way are distinct
states of the chart, the fuel plus their number exceeds the number of states,
and no chain of defaults from a history state of the list comes back. -/
structure Call (fuel : Nat) (seen ts : List Nat) : Prop where
  nodup : seen.Nodup
  hist : ∀ x ∈ seen, c.isHistory x = true ∧ x < c.size
  enough : c.size + 1 ≤ fuel + seen.length
  lt : ∀ x ∈ ts, x < c.size
  acyclic : ∀ x ∈ ts, c.isHistory x = true → x ∉ seen ∧ c.defaultsAcyclic fuel seen x = true

theorem zero_not_history (hwf : c.WF) : c.isHistory 0 = false := by
  have h := hwf.1
  simp only [chartOk, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  cases hh : c.isHistory 0
  · rfl
  · obtain ⟨p, hp⟩ := c.hist_parent hwf h.1.1.1.1 hh
    rw [h.1.2] at hp
    cases hp

/-- A call has fuel left: the history states on the way leave out state 0,
so they number fewer than the states. -/
theorem Call.pos (hwf : c.WF) {fuel : Nat} {seen ts : List Nat} (h : c.Call fuel seen ts) :
    ∃ f, fuel = f + 1 := by
  have hsub : ∀ x ∈ seen, x ∈ List.range' 1 (c.size - 1) := by
    intro x hx
    obtain ⟨hh, hl⟩ := h.hist x hx
    have : x ≠ 0 := fun e => by rw [e, c.zero_not_history hwf] at hh; cases hh
    simp only [List.mem_range'_1]
    omega
  have := h.nodup.length_le_of_subset hsub
  simp only [List.length_range'] at this
  have := h.enough
  exact ⟨fuel - 1, by omega⟩

theorem Call.top (hwf : c.WF) {ts : List Nat} (hl : ∀ x ∈ ts, x < c.size) :
    c.Call (c.size + 1) [] ts := by
  refine ⟨List.nodup_nil, by simp, by simp, hl, fun x hx hh => ⟨by simp, ?_⟩⟩
  have := (hwf.2.1 x (hl x hx)).2.2
  simpa [noDefaultCycle, hh] using this

theorem Call.next (hwf : c.WF) (hsep : c.HistorySeparated) {f : Nat} {seen ts : List Nat}
    (h : c.Call (f + 1) seen ts) {x : Nat} (hx : x ∈ ts) (hh : c.isHistory x = true) :
    c.Call f (x :: seen) (c.historyDefault x).1 := by
  obtain ⟨hxs, hac⟩ := h.acyclic x hx hh
  obtain ⟨p, hp⟩ := c.hist_parent hwf (h.lt x hx) hh
  obtain ⟨-, hdesc, -, hnw⟩ := c.historyDefault_facts hwf hsep (h.lt x hx) hh hp
  refine ⟨List.nodup_cons.2 ⟨hxs, h.nodup⟩, fun y hy => ?hist, ?enough,
    fun y hy => c.lt_size_of_isDescendant (hdesc y hy), fun y hy hyh => ?acyc⟩
  case enough =>
    have := h.enough
    simp only [List.length_cons]
    omega
  case hist =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨hh, h.lt y hx⟩
    · exact h.hist y hy
  case acyc =>
    unfold defaultsAcyclic at hac
    split at hac
    · rename_i ts' rs hd
      have hD : (c.historyDefault x).1 = ts' := by simp [historyDefault, hd]
      rw [hD] at hy
      have := List.all_eq_true.1 hac y hy
      simp only [hyh, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact ⟨by simp [this.1.1, this.1.2], this.2⟩
    · rename_i hd
      exact absurd (hnw (fun ts rs e => hd ts rs e) y hy) (by simp [hyh])

/-- Where a state of the effective targets comes from: a state of the list
that is not a history state, or a history state, below whose parent it
lies. -/
def Origin (x y : Nat) : Prop :=
  (c.isHistory x = false ∧ y = x) ∨
    (c.isHistory x = true ∧ ∃ p, c.parent x = some p ∧ c.isDescendant y p = true)

theorem origin_of_default (hwf : c.WF) (hsep : c.HistorySeparated) {x z y p : Nat}
    (hl : x < c.size) (hh : c.isHistory x = true) (hp : c.parent x = some p)
    (hz : z ∈ (c.historyDefault x).1) (ho : c.Origin z y) : c.isDescendant y p = true := by
  have hzp := (c.historyDefault_facts hwf hsep hl hh hp).2.1 z hz
  rcases ho with ⟨-, rfl⟩ | ⟨-, q, hq, hyq⟩
  · exact hzp
  · obtain ⟨q', hq', -, hu⟩ := c.isDescendant_iff_parent.1 hzp
    rw [hq] at hq'
    cases hq'
    exact c.desc_of_desc_under hyq hu

theorem eff_facts (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record} (hr : c.RecordGood r) :
    ∀ (fuel : Nat) (seen ts : List Nat), c.Call fuel seen ts →
      (∀ y ∈ c.effTargetsAux r fuel seen ts,
        y < c.size ∧ c.isHistory y = false ∧ ∃ x ∈ ts, c.Origin x y) ∧
      (∀ x ∈ ts, ∃ y ∈ c.effTargetsAux r fuel seen ts, c.Origin x y) := by
  intro fuel
  induction fuel with
  | zero => intro seen ts h; obtain ⟨f, hf⟩ := h.pos c hwf; cases hf
  | succ f ih =>
    intro seen ts h
    have one : ∀ x ∈ ts, (∀ y ∈ c.effOne r f seen x,
        y < c.size ∧ c.isHistory y = false ∧ c.Origin x y) ∧
        ∃ y ∈ c.effOne r f seen x, c.Origin x y := by
      intro x hx
      unfold effOne
      split
      · rename_i hh
        have hxs := (h.acyclic x hx hh).1
        simp only [List.contains_eq_mem, decide_eq_true_eq, hxs, ite_false]
        obtain ⟨p, hp⟩ := c.hist_parent hwf (h.lt x hx) hh
        split
        · rename_i held he
          obtain ⟨-, q, hq, hheld⟩ := hr.held x held he
          rw [hp] at hq
          cases hq
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (restores_some he).2
          exact ⟨fun y hy => ⟨(hheld y hy).1, (hheld y hy).2.1, Or.inr ⟨hh, p, hp,
              (hheld y hy).2.2⟩⟩,
            y, hy, Or.inr ⟨hh, p, hp, (hheld y hy).2.2⟩⟩
        · have hn := h.next c hwf hsep hx hh
          obtain ⟨ihA, ihB⟩ := ih _ _ hn
          obtain ⟨hne, -⟩ := c.historyDefault_facts hwf hsep (h.lt x hx) hh hp
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
          obtain ⟨y, hy, hoy⟩ := ihB z hz
          refine ⟨fun y hy => ?_, y, hy, Or.inr ⟨hh, p, hp,
            c.origin_of_default hwf hsep (h.lt x hx) hh hp hz hoy⟩⟩
          obtain ⟨h1, h2, z, hz, hoz⟩ := ihA y hy
          exact ⟨h1, h2, Or.inr ⟨hh, p, hp,
            c.origin_of_default hwf hsep (h.lt x hx) hh hp hz hoz⟩⟩
      · rename_i hh
        simp only [Bool.not_eq_true] at hh
        refine ⟨fun y hy => ?_, x, by simp, Or.inl ⟨hh, rfl⟩⟩
        rw [List.mem_singleton.1 hy]
        exact ⟨h.lt x hx, hh, Or.inl ⟨hh, rfl⟩⟩
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, hy⟩ := c.mem_effTargetsAux.1 hy
      obtain ⟨h1, h2, h3⟩ := (one x hx).1 y hy
      exact ⟨h1, h2, x, hx, h3⟩
    · obtain ⟨y, hy, ho⟩ := (one x hx).2
      exact ⟨y, c.mem_effTargetsAux.2 ⟨x, hx, hy⟩, ho⟩

theorem effOne_facts (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record}
    (hr : c.RecordGood r) {f : Nat} {seen ts : List Nat} (h : c.Call (f + 1) seen ts)
    {x : Nat} (hx : x ∈ ts) {y : Nat} (hy : y ∈ c.effOne r f seen x) :
    y ∈ c.effTargetsAux r (f + 1) seen ts ∧ c.Origin x y := by
  refine ⟨c.mem_effTargetsAux.2 ⟨x, hx, hy⟩, ?_⟩
  obtain ⟨-, -, z, hz, ho⟩ := (c.eff_facts hwf hsep hr _ _ _ h).1 y
    (c.mem_effTargetsAux.2 ⟨x, hx, hy⟩)
  -- `z` and `x` both put `y` in; read the origin from `x` itself.
  unfold effOne at hy
  split at hy
  · rename_i hh
    have hxs := (h.acyclic x hx hh).1
    simp only [List.contains_eq_mem, decide_eq_true_eq, hxs, ite_false] at hy
    obtain ⟨p, hp⟩ := c.hist_parent hwf (h.lt x hx) hh
    refine Or.inr ⟨hh, p, hp, ?_⟩
    split at hy
    · rename_i held he
      obtain ⟨-, q, hq, hheld⟩ := hr.held x held he
      rw [hp] at hq
      cases hq
      exact (hheld y hy).2.2
    · obtain ⟨-, -, z', hz', ho'⟩ :=
        (c.eff_facts hwf hsep hr _ _ _ (h.next c hwf hsep hx hh)).1 y hy
      exact c.origin_of_default hwf hsep (h.lt x hx) hh hp hz' ho'
  · rename_i hh
    simp only [Bool.not_eq_true] at hh
    exact Or.inl ⟨hh, List.mem_singleton.1 hy⟩

/-- What a history state puts in beside a state is that state or apart from
it: each of its records holds the state, and its default leaves it apart. -/
theorem beside_apart (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record}
    (hr : c.RecordGood r) {f : Nat} {seen ts : List Nat} (h : c.Call (f + 1) seen ts)
    {a b : Nat} (ha : a ∈ ts) (hb : c.beside a b = true) {y : Nat}
    (hy : y ∈ c.effOne r f seen a) (hne : y ≠ b) : c.Apart y b := by
  obtain ⟨hha, hbh⟩ := c.beside_kinds hb
  simp only [beside, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hb
  obtain ⟨⟨-, hpb⟩, hdef⟩ := hb
  obtain ⟨p, hp⟩ := c.hist_parent hwf (h.lt a ha) hha
  simp only [hp, Bool.and_eq_true] at hpb
  obtain ⟨hforced, hkind⟩ := hpb
  unfold effOne at hy
  simp only [hha, List.contains_eq_mem, decide_eq_true_eq, (h.acyclic a ha hha).1, ite_false,
    ite_true] at hy
  cases hra : r.restores a with
  | some held =>
    rw [hra] at hy
    obtain ⟨cfg, q, hcfg, hq, hqc, hv⟩ := hr.fromCfg a held hra
    rw [hp] at hq
    cases hq
    have hbc := c.forced_mem hwf hcfg hqc hbh hforced
    have hbv : b ∈ held := by
      rw [hv, c.mem_recordOf_iff]
      refine ⟨hbc.1, ?_⟩
      split
      · rename_i hk
        exact ⟨by simpa [hk] using hkind, hbc.2⟩
      · rename_i hk
        simpa [hk] using hkind
    exact hr.compat a held hra y hy b hbv hne
  | none =>
    rw [hra] at hy
    obtain ⟨-, -, w, hw, ho⟩ :=
      (c.eff_facts hwf hsep hr _ _ _ (h.next c hwf hsep ha hha)).1 y hy
    rcases ho with ⟨-, e⟩ | ⟨hwh, -⟩
    · subst e
      rcases (hdef _ hw).2 with e | e
      · exact absurd e hne
      · exact c.apart_iff.1 e
    · simp [(hdef w hw).1] at hwh

/-- A state of the default a history state puts in, when the default names
no history state. -/
theorem default_of_eff (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record}
    (hr : c.RecordGood r) {f : Nat} {seen ts : List Nat} (h : c.Call (f + 1) seen ts)
    {z y : Nat} (hz : z ∈ ts) (hzh : c.isHistory z = true)
    (hnd : ∀ x ∈ (c.historyDefault z).1, c.isHistory x = false)
    (hy : y ∈ c.effTargetsAux r f (z :: seen) (c.historyDefault z).1) :
    y ∈ (c.historyDefault z).1 := by
  obtain ⟨-, -, w, hw, ho⟩ := (c.eff_facts hwf hsep hr _ _ _ (h.next c hwf hsep hz hzh)).1 y hy
  rcases ho with ⟨-, e⟩ | ⟨hwh, -⟩
  · rw [e]
    exact hw
  · simp [hnd w hw] at hwh

/-- What two history states of nested parents put in, when their records
agree, is apart: two atomic states of one legal configuration, or states of
their defaults. -/
theorem nest_apart (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record}
    (hr : c.RecordGood r) {f : Nat} {seen ts : List Nat} (h : c.Call (f + 1) seen ts)
    {a b : Nat} (ha : a ∈ ts) (hb : b ∈ ts) (hn : c.nestPair a b = true) (hag : c.Agree r a b)
    {ya yb : Nat} (hya : ya ∈ c.effOne r f seen a) (hyb : yb ∈ c.effOne r f seen b)
    (hne : ya ≠ yb) : c.Apart ya yb := by
  simp only [nestPair, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hn
  obtain ⟨⟨⟨⟨⟨⟨hha, hhb⟩, hka⟩, hpq⟩, hda⟩, hdb⟩, hcross⟩ := hn
  unfold effOne at hya hyb
  simp only [hha, hhb, List.contains_eq_mem, decide_eq_true_eq, (h.acyclic a ha hha).1,
    (h.acyclic b hb hhb).1, ite_false, ite_true] at hya hyb
  rcases hag with ⟨hra, hrb⟩ | ⟨cfg, p, q, hcfg, hp, hq, -, hra, hrb⟩
  · rw [hra] at hya
    rw [hrb] at hyb
    have h1 := c.default_of_eff hwf hsep hr h ha hha hda hya
    have h2 := c.default_of_eff hwf hsep hr h hb hhb hdb hyb
    rcases hcross ya h1 yb h2 with e | e
    · exact absurd e hne
    · exact c.apart_iff.1 e
  · rw [hra] at hya
    rw [hrb] at hyb
    simp only [hp, hq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hpq
    obtain ⟨-, hkb⟩ := hpq
    have hya2 : ya ∈ c.recordOf cfg p a := hya
    have hyb2 : yb ∈ c.recordOf cfg q b := hyb
    rw [c.mem_recordOf_iff] at hya2 hyb2
    have hya' : ya ∈ cfg ∧ c.isAtomic ya = true := by
      rw [ite_eq_left hka] at hya2
      exact ⟨hya2.1, hya2.2.1⟩
    have hyb' : yb ∈ cfg ∧ c.isAtomic yb = true := by
      by_cases hk : c.kind b = .history .deep
      · rw [ite_eq_left hk] at hyb2
        exact ⟨hyb2.1, hyb2.2.1⟩
      · rw [ite_eq_right hk] at hyb2
        have hyb := hyb2
        refine ⟨hyb.1, ?_⟩
        rcases hkb with hkb | hkb
        · exact absurd hkb hk
        · exact hkb yb ((c.mem_childStates_iff hwf).2 ⟨hyb.2, (hcfg.states yb hyb.1).2⟩)
    exact hcfg.apart_atomic hwf hya'.1 hyb'.1 hya'.2 hyb'.2 hne

theorem pairwise_mem {R : Nat → Nat → Prop} :
    ∀ {l : List Nat}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact Or.inl (h.1 b h2)
    · subst h2; exact Or.inr (h.1 a h1)
    · exact pairwise_mem h.2 h1 h2 hne

/-- **The effective targets of a good list are apart.** -/
theorem eff_compat (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record} (hr : c.RecordGood r) :
    ∀ (fuel : Nat) (seen ts : List Nat), c.Call fuel seen ts → c.GoodListR r ts →
      c.Compatible (c.effTargetsAux r fuel seen ts) := by
  intro fuel
  induction fuel with
  | zero => intro seen ts h; obtain ⟨f, hf⟩ := h.pos c hwf; cases hf
  | succ f ih =>
    intro seen ts h hg y1 hy1 y2 hy2 hne
    obtain ⟨x1, hx1, hy1⟩ := c.mem_effTargetsAux.1 hy1
    obtain ⟨x2, hx2, hy2⟩ := c.mem_effTargetsAux.1 hy2
    -- Within the part one state puts in.
    have within : ∀ x ∈ ts, c.Compatible (c.effOne r f seen x) := by
      intro x hx a ha b hb hab
      unfold effOne at ha hb
      split at ha
      · rename_i hh
        have hxs := (h.acyclic x hx hh).1
        simp only [hh, List.contains_eq_mem, decide_eq_true_eq, hxs, ite_false, ite_true] at ha hb
        split at ha
        · rename_i held he
          rw [he] at hb
          exact hr.compat x held he a ha b hb hab
        · rename_i he
          rw [he] at hb
          obtain ⟨p, hp⟩ := c.hist_parent hwf (h.lt x hx) hh
          exact ih _ _ (h.next c hwf hsep hx hh)
            (c.goodListR_of_good (c.historyDefault_facts hwf hsep (h.lt x hx) hh hp).2.2.1 r)
            a ha b hb hab
      · rename_i hh
        simp only [hh] at hb
        rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb] at hab
        exact absurd rfl hab
    by_cases hx : x1 = x2
    · subst hx
      exact within x1 hx1 y1 hy1 y2 hy2 hne
    -- Across two states of the list.
    have cross : ∀ {a b ya yb}, a ∈ ts → b ∈ ts → c.specPair a b = true →
        (c.separatedPair a b = true ∨ (c.nestPair a b = true ∧ c.Agree r a b) ∨
          (c.nestPair b a = true ∧ c.Agree r b a)) →
        ya ∈ c.effOne r f seen a → yb ∈ c.effOne r f seen b →
        ya ≠ yb → c.Apart ya yb := by
      intro a b ya yb ha hb hsp hD hya hyb hyab
      rcases hD with hsep' | ⟨hn, hag⟩ | ⟨hn, hag⟩
      rotate_left
      · exact c.nest_apart hwf hsep hr h ha hb hn hag hya hyb hyab
      · exact (c.nest_apart hwf hsep hr h hb ha hn hag hyb hya (Ne.symm hyab)).symm c
      have oa := (c.effOne_facts hwf hsep hr h ha hya).2
      have ob := (c.effOne_facts hwf hsep hr h hb hyb).2
      simp only [separatedPair, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        bne_iff_ne, ne_eq] at hsep'
      rcases hsep' with (((⟨hna, hnb⟩ | htw) | ⟨hanc, hap⟩) | hbs) | hbs
      · -- Two states that are not history states.
        rcases oa with ⟨-, rfl⟩ | ⟨hh, -⟩
        · rcases ob with ⟨-, rfl⟩ | ⟨hh, -⟩
          · simp only [specPair, hna, hnb, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
              Bool.false_or] at hsp
            exact ⟨hsp.1.1.1, hsp.1.1.2, hsp.2⟩
          · simp [hh] at hnb
        · simp [hh] at hna
      · -- Twins restore the same states or enter their defaults.
        simp only [twins, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at htw
        obtain ⟨⟨⟨⟨⟨hha, hk⟩, hpar⟩, hda⟩, hdb⟩, hcross⟩ := htw
        have hhb : c.isHistory b = true := by
          unfold isHistory at hha ⊢; rw [← hk]; exact hha
        have hres := hr.coherent a b hha hhb hpar hk
        unfold effOne at hya hyb
        simp only [hha, hhb, List.contains_eq_mem, decide_eq_true_eq, (h.acyclic a ha hha).1,
          (h.acyclic b hb hhb).1, ite_false, ite_true] at hya hyb
        cases hra : r.restores a with
        | some held =>
          rw [hra] at hya
          rw [← hres, hra] at hyb
          exact hr.compat a held hra ya hya yb hyb hyab
        | none =>
          rw [hra] at hya
          rw [← hres, hra] at hyb
          have pick : ∀ {z y}, z ∈ ts → c.isHistory z = true →
              (∀ x ∈ (c.historyDefault z).1, c.isHistory x = false) →
              y ∈ c.effTargetsAux r f (z :: seen) (c.historyDefault z).1 →
              y ∈ (c.historyDefault z).1 := by
            intro z y hz hzh hnd hy
            obtain ⟨-, -, w, hw, ho⟩ := (c.eff_facts hwf hsep hr _ _ _
              (h.next c hwf hsep hz hzh)).1 y hy
            rcases ho with ⟨-, rfl⟩ | ⟨hwh, -⟩
            · exact hw
            · simp [hnd w hw] at hwh
          have h1 := pick ha hha hda hya
          have h2 := pick hb hhb hdb hyb
          rcases hcross ya h1 yb h2 with e | e
          · exact absurd e hyab
          · exact (c.apart_iff).1 e
      · -- Anchors apart.
        have under : ∀ {z y}, c.Origin z y → c.Under y (c.anchor z) := by
          intro z y ho
          rcases ho with ⟨hzh, rfl⟩ | ⟨hzh, p, hp, hyp⟩
          · simp [anchor, hzh, Under.refl]
          · simp only [anchor, hzh, ite_true, hp, Option.getD_some]
            exact Or.inr hyp
        exact ((c.apart_iff).1 hap).under c hanc (under oa) (under ob) |>.2
      · -- A history state beside a state.
        rcases ob with ⟨-, rfl⟩ | ⟨hh, -⟩
        · exact c.beside_apart hwf hsep hr h ha hbs hya hyab
        · exact absurd hh (by simp [(c.beside_kinds hbs).2])
      · rcases oa with ⟨-, rfl⟩ | ⟨hh, -⟩
        · exact (c.beside_apart hwf hsep hr h hb hbs hyb (Ne.symm hyab)).symm c
        · exact absurd hh (by simp [(c.beside_kinds hbs).2])
    rcases pairwise_mem hg.2 hx1 hx2 hx with hr12 | hr21
    · exact cross hx1 hx2 hr12.1 hr12.2 hy1 hy2 hne
    · exact (cross hx2 hx1 hr21.1 hr21.2 hy2 hy1 (Ne.symm hne)).symm c

/-- **The effective targets of a list that is not empty are not empty.** -/
theorem eff_ne_nil (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record} (hr : c.RecordGood r)
    {fuel : Nat} {seen ts : List Nat} (h : c.Call fuel seen ts) (hne : ts ≠ []) :
    c.effTargetsAux r fuel seen ts ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨y, hy, -⟩ := (c.eff_facts hwf hsep hr _ _ _ h).2 x hx
  exact List.ne_nil_of_mem hy

/-- **The effective targets after a change of record.** Suppose the record
changes only for history states whose parent's subtree lies inside a set
whenever it meets the set. Then every effective target that lay in the set
still does. -/
theorem eff_change (hwf : c.WF) (hsep : c.HistorySeparated) {r0 r1 : Record}
    (hr0 : c.RecordGood r0) (hr1 : c.RecordGood r1) (P : Nat → Prop)
    (hP : ∀ h p, c.isHistory h = true → c.parent h = some p → r1.restores h ≠ r0.restores h →
      (∃ y, c.isDescendant y p = true ∧ P y) → ∀ y, c.isDescendant y p = true → P y) :
    ∀ (fuel : Nat) (seen ts : List Nat), c.Call fuel seen ts →
      (∀ y ∈ c.effTargetsAux r0 fuel seen ts, P y) →
        ∀ y ∈ c.effTargetsAux r1 fuel seen ts, P y :=
          by
  intro fuel
  induction fuel with
  | zero => intro seen ts h; obtain ⟨f, hf⟩ := h.pos c hwf; cases hf
  | succ f ih =>
    intro seen ts h hold y hy
    obtain ⟨x, hx, hy⟩ := c.mem_effTargetsAux.1 hy
    have hsub : ∀ z ∈ c.effOne r0 f seen x, P z := fun z hz =>
      hold z (c.mem_effTargetsAux.2 ⟨x, hx, hz⟩)
    by_cases hh : c.isHistory x = true
    · obtain ⟨p, hp⟩ := c.hist_parent hwf (h.lt x hx) hh
      have hxs := (h.acyclic x hx hh).1
      by_cases hch : r1.restores x = r0.restores x
      · unfold effOne at hy hsub
        simp only [hh, List.contains_eq_mem, decide_eq_true_eq, hxs, ite_false, ite_true]
          at hy hsub
        rw [hch] at hy
        split at hy
        · rename_i held he
          rw [he] at hsub
          exact hsub y hy
        · rename_i he
          rw [he] at hsub
          exact ih _ _ (h.next c hwf hsep hx hh) hsub y hy
      · obtain ⟨y0, hy0, ho0⟩ := (c.eff_facts hwf hsep hr0 _ _ _ h).2 x hx
        rcases ho0 with ⟨hnh, -⟩ | ⟨-, q, hq, hy0q⟩
        · simp [hh] at hnh
        rw [hp] at hq
        cases hq
        have ho := (c.effOne_facts hwf hsep hr1 h hx hy).2
        rcases ho with ⟨hnh, -⟩ | ⟨-, q, hq, hyq⟩
        · simp [hh] at hnh
        rw [hp] at hq
        cases hq
        exact hP x p hh hp hch ⟨y0, hy0q, hold y0 hy0⟩ y hyq
    · unfold effOne at hy hsub
      simp only [hh, Bool.false_eq_true, ite_false] at hy hsub
      exact hsub y hy

/-- The domain of a transition holds its effective targets. -/
theorem effTargets_inside_domain {r : Record} {t : Transition} {d : Dom}
    (h : c.domain r t = some d) : ∀ y ∈ c.effTargets r t.targets, c.inside y d = true := by
  unfold domain at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · rename_i hint
      cases h
      simp only [Bool.and_eq_true, List.all_eq_true] at hint
      exact hint.2
    · cases h
      intro y hy
      simp only [findLCCA]
      split
      · rename_i a ha
        have := List.find?_some ha
        simp only [Bool.and_eq_true, List.all_eq_true] at this
        exact this.2 y hy
      · rfl

end Chart
end ScxmlCore
