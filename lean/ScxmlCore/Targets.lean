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

/-- Two distinct states of a legal configuration, neither below the other,
are apart. -/
theorem Legal.apart {c : Chart} (hwf : c.WF) {cfg : List Nat} (h : c.Legal cfg) {x y : Nat}
    (hx : x ∈ cfg) (hy : y ∈ cfg) (nd1 : c.isDescendant x y = false)
    (nd2 : c.isDescendant y x = false) (hne : x ≠ y) : c.Apart x y := by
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

/-- Two distinct atomic states of a legal configuration are apart. -/
theorem Legal.apart_atomic {c : Chart} (hwf : c.WF) {cfg : List Nat} (h : c.Legal cfg)
    {x y : Nat} (hx : x ∈ cfg) (hy : y ∈ cfg) (hxa : c.isAtomic x = true)
    (hya : c.isAtomic y = true) (hne : x ≠ y) : c.Apart x y :=
  h.apart hwf hx hy (c.not_desc_of_atomic hwf hya) (c.not_desc_of_atomic hwf hxa) hne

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

/-- What the record restores after the exits is the record of a state that
was exited, or was there before them. -/
theorem recordExits_some (hwf : c.WF) {cfg : List Nat} {r : Record} {order : List Nat}
    {h : Nat} {v : List Nat} (he : (c.recordExits cfg r order).restores h = some v) :
    (c.isHistory h = true ∧ ∃ p, c.parent h = some p ∧ p ∈ order ∧ v = c.recordOf cfg p h) ∨
      r.restores h = some v := by
  rw [c.recordExits_restores hwf] at he
  split at he
  · rename_i hc
    obtain ⟨hh, p, hp, hpo⟩ := hc
    rw [hp, Option.map_some] at he
    split at he
    · rename_i hv
      cases he
      exact Or.inl ⟨hh, p, hp, hpo, (Option.some.inj hv).symm⟩
    · cases he
  · exact Or.inr he

/-- What the exits record from a legal configuration keeps the record good. -/
theorem recordExits_good (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {r : Record}
    (hr : c.RecordGood r) {order : List Nat} (hord : ∀ s ∈ order, s ∈ cfg) :
    c.RecordGood (c.recordExits cfg r order) := by
  refine ⟨fun h v he => ?_, fun h v he => ?_, fun h1 h2 hh1 hh2 hp hk => ?_,
    fun h v he => ?_⟩
  · rcases c.recordExits_some hwf he with ⟨hh, p, hp, -, rfl⟩ | he
    · refine ⟨hh, p, hp, fun x hx => ?_⟩
      rw [c.mem_recordOf_iff] at hx
      refine ⟨(hcfg.states x hx.1).1, (hcfg.states x hx.1).2, ?_⟩
      split at hx
      · exact hx.2.2
      · exact c.isDescendant_of_parent hwf hx.2
    · exact hr.held h v he
  · rcases c.recordExits_some hwf he with ⟨-, p, hp, hpo, rfl⟩ | he
    · intro x hx y hy hne
      rw [c.mem_recordOf_iff] at hx hy
      by_cases hk : c.kind h = .history .deep
      · simp only [hk, ite_true] at hx hy
        exact hcfg.apart_atomic hwf hx.1 hy.1 hx.2.1 hy.2.1 hne
      · simp only [hk, ite_false] at hx hy
        rcases c.compound_or_parallel_of_child hwf hp with hc | hpar
        · obtain ⟨z, -, -, hz⟩ := hcfg.compound p (hord p hpo) hc
          have hxs := (c.mem_childStates_iff hwf).2 ⟨hx.2, (hcfg.states x hx.1).2⟩
          have hys := (c.mem_childStates_iff hwf).2 ⟨hy.2, (hcfg.states y hy.1).2⟩
          exact absurd ((hz x hxs hx.1).trans (hz y hys hy.1).symm) hne
        · exact c.apart_children hwf hpar hx.2 hy.2 hne
    · exact hr.compat h v he
  · have hrec : ∀ p, c.recordOf cfg p h1 = c.recordOf cfg p h2 := by
      intro p; unfold recordOf; rw [hk]
    simp only [c.recordExits_restores hwf, hh1, hh2, hp, hrec, hr.coherent h1 h2 hh1 hh2 hp hk]
  · rcases c.recordExits_some hwf he with ⟨-, p, hp, hpo, rfl⟩ | he
    · exact ⟨cfg, p, hcfg, hp, hord p hpo, rfl⟩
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

/-! ## The records of nested parents -/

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

theorem Agree.none_iff {r : Record} {a b : Nat} (h : c.Agree r a b) :
    r.restores a = none ↔ r.restores b = none := by
  rcases h with ⟨h1, h2⟩ | ⟨cfg, p, q, -, -, -, -, h1, h2⟩ <;> simp [h1, h2]

/-- The records of the history children of one parent agree, whatever is
active: every exit of the parent records all of them. -/
def Siblings (r : Record) : Prop :=
  ∀ a b, c.isHistory a = true → c.isHistory b = true → c.parent a = c.parent b → c.Agree r a b

/-- What is known of the records while `p` is not active: when the history
children of `p` hold nothing, no history state below `p` does, since `p` was
never exited; and the records of nested parents agree. -/
def Idle (r : Record) (p : Nat) : Prop :=
  ∀ a b q, c.isHistory a = true → c.parent a = some p → c.isHistory b = true →
    c.parent b = some q → c.isDescendant q p = true →
      (r.restores a = none → r.restores b = none) ∧ (c.forced p q = true → c.Agree r a b)

/-- The records of siblings agree, and every parent that is not active is
`Idle`: every exit of a parent records all its history children, and those
of the active states below it, from one configuration, and a state below it
is exited only while it is active. -/
def NestInv (cfg : List Nat) (r : Record) : Prop :=
  c.Siblings r ∧ ∀ p, p ∉ cfg → c.Idle r p

theorem idle_nil (p : Nat) : c.Idle [] p :=
  fun a b _ _ _ _ _ _ => ⟨fun _ => by simp [Record.restores, Record.get?], fun _ => c.agree_nil a b⟩

theorem nestInv_nil (cfg : List Nat) : c.NestInv cfg [] :=
  ⟨fun a b _ _ _ => c.agree_nil a b, fun p _ => c.idle_nil p⟩

theorem NestInv.mono {c : Chart} {cfg cfg' : List Nat} {r : Record} (h : c.NestInv cfg r)
    (hs : ∀ x ∈ cfg, x ∈ cfg') : c.NestInv cfg' r :=
  ⟨h.1, fun p hp => h.2 p fun hp' => hp (hs p hp')⟩

theorem lt_size_of_isHistory {h : Nat} (hh : c.isHistory h = true) : h < c.size := by
  refine Classical.byContradiction fun hl => ?_
  have : c.st h = default := by
    unfold st Array.getD
    exact dite_eq_right hl
  rw [isHistory, kind, this] at hh
  cases hh

/-- The exits of states that are active and closed downward keep what is
known of the records. -/
theorem nestInv_exits (hwf : c.WF) {cfg cfg1 : List Nat} (hcfg : c.Legal cfg) {r : Record}
    (hinv : c.NestInv cfg r) {order : List Nat} (hord : ∀ s ∈ order, s ∈ cfg)
    (hdown : ∀ s ∈ order, ∀ x ∈ cfg, c.isDescendant x s = true → x ∈ order)
    (hcfg1 : ∀ x, x ∈ cfg1 ↔ x ∈ cfg ∧ x ∉ order) :
    c.NestInv cfg1 (c.recordExits cfg r order) := by
  have fresh : ∀ {a p}, c.isHistory a = true → c.parent a = some p → p ∈ order →
      (c.recordExits cfg r order).restores a = some (c.recordOf cfg p a) := fun ha hp hpo =>
    c.recordExits_fresh hwf ha hp hpo (c.recordOf_ne_nil hwf hcfg (hord _ hpo) hp)
  have same : ∀ {a p}, c.parent a = some p → p ∉ order →
      (c.recordExits cfg r order).restores a = r.restores a := fun hp hpo =>
    c.recordExits_same hwf fun p' hp' => by rw [hp] at hp'; cases hp'; exact hpo
  refine ⟨fun a b ha hb hab => ?_, fun p hp1 a b q ha hpa hb hqb hqp => ?_⟩
  · obtain ⟨p, hp⟩ := c.hist_parent hwf (c.lt_size_of_isHistory ha) ha
    have hp' := hab ▸ hp
    by_cases hpo : p ∈ order
    · exact Or.inr ⟨cfg, p, p, hcfg, hp, hp', hord p hpo, fresh ha hp hpo, fresh hb hp' hpo⟩
    · have := hinv.1 a b ha hb hab
      unfold Agree at this ⊢
      rwa [same hp hpo, same hp' hpo]
  · by_cases hpo : p ∈ order
    · have hpc := hord p hpo
      refine ⟨fun hn => ?_, fun hf => ?_⟩
      · rw [fresh ha hpa hpo] at hn
        cases hn
      · obtain ⟨hqc, -⟩ := c.forced_mem hwf hcfg hpc
          (c.parent_facts hwf (c.lt_size_of_parent hqb) hqb).2.1 hf
        exact Or.inr ⟨cfg, p, q, hcfg, hpa, hqb, hpc, fresh ha hpa hpo,
          fresh hb hqb (hdown p hpo q hqc hqp)⟩
    · have hpc : p ∉ cfg := fun h => hp1 ((hcfg1 p).2 ⟨h, hpo⟩)
      have hqo : q ∉ order := fun h => hpc (hcfg.under (hord q h) (Or.inr hqp))
      have := hinv.2 p hpc a b q ha hpa hb hqb hqp
      unfold Agree at this ⊢
      rwa [same hpa hpo, same hqb hqo]

/-- What is known of the records when an entry below the domain `d` reads
them: the exits left nothing active inside `d`. -/
def NestBelow (r : Record) (d : Dom) : Prop :=
  c.Siblings r ∧ ∀ p, c.inside p d = true → c.Idle r p

theorem nestBelow_nil (d : Dom) : c.NestBelow [] d :=
  ⟨fun a b _ _ _ => c.agree_nil a b, fun p _ => c.idle_nil p⟩

theorem nestPair_nested {a b : Nat} (h : c.nestPair a b = true) : ∃ p q, c.Nested a b p q := by
  simp only [nestPair, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hha, hhb⟩, -⟩, hpq⟩, -⟩, -⟩ := h
  split at hpq
  · rename_i p q hpa hpb
    exact ⟨p, q, hha, hhb, hpa, hpb, hpq⟩
  · cases hpq

/-! ## Lists of targets -/

theorem spec_pairwise :
    ∀ {l : List Nat}, c.spec l = true → l.Pairwise (fun a b => c.specPair a b = true)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    simp only [spec, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, spec_pairwise h.2⟩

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

/-- The initial list of a compound state is not empty and lies below it. -/
theorem compound_facts (hwf : c.WF) {s : Nat} (hs : s < c.size) (hc : c.isCompound s = true) :
    (c.st s).initial ≠ [] ∧ ∀ x ∈ (c.st s).initial, c.isDescendant x s = true := by
  have hk := c.kindOk_of hwf hs
  simp only [kindOk, c.kind_of_isCompound hc, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true] at hk
  exact ⟨by simpa using hk.1.1.1.2, hk.1.2⟩

/-- The default of a history state: not empty, below its parent, and a
target list the chart writes or a list that names no history state. -/
theorem historyDefault_facts (hwf : c.WF) {h p : Nat} (hl : h < c.size)
    (hh : c.isHistory h = true) (hp : c.parent h = some p) :
    (c.historyDefault h).1 ≠ [] ∧ (∀ x ∈ (c.historyDefault h).1, c.isDescendant x p = true) ∧
      ((∃ rs, (c.st h).historyDefault = some (.written (c.historyDefault h).1 rs) ∧
          c.targetList (c.historyDefault h).1 = true) ∨
        ((∀ ts rs, (c.st h).historyDefault ≠ some (.written ts rs)) ∧
          ∀ x ∈ (c.historyDefault h).1, c.isHistory x = false)) := by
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
        refine ⟨by simpa using hne, fun x hx => ?_, Or.inl ⟨rs, rfl, htl⟩⟩
        have := hall x hx
        cases k with
        | shallow => exact c.isDescendant_of_parent hwf (by simpa using this)
        | deep => exact this
      | parentsDefault =>
        have hD : (c.historyDefault h).1 = c.parentsDefault h := by simp [historyDefault, hd]
        rw [hD]
        have hcp := c.compound_or_parallel_of_child hwf hp
        have hcs := c.childStates_ne_nil hwf hpl hcp
        have hchild : ∀ x ∈ c.childStates p, c.isDescendant x p = true ∧
            c.isHistory x = false := fun x hx => by
          obtain ⟨hxp, hxh⟩ := (c.mem_childStates_iff hwf).1 hx
          exact ⟨c.isDescendant_of_parent hwf hxp, hxh⟩
        suffices h3 : c.parentsDefault h ≠ [] ∧ ∀ x ∈ c.parentsDefault h,
            c.isDescendant x p = true ∧ c.isHistory x = false from
          ⟨h3.1, fun x hx => (h3.2 x hx).1, Or.inr ⟨by simp, fun x hx => (h3.2 x hx).2⟩⟩
        unfold parentsDefault
        simp only [hp]
        split
        · exact ⟨hcs, hchild⟩
        · rename_i hpar
          obtain ⟨hne, hdesc⟩ := c.compound_facts hwf hpl (by simpa [hpar] using hcp)
          split
          · exact ⟨by cases hc : c.childStates p <;> simp_all,
              fun x hx => hchild x (List.mem_of_mem_take hx)⟩
          · rename_i hany
            exact ⟨hne, fun x hx => ⟨hdesc x hx, by simp_all⟩⟩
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

theorem Call.next (hwf : c.WF) {f : Nat} {seen ts : List Nat}
    (h : c.Call (f + 1) seen ts) {x : Nat} (hx : x ∈ ts) (hh : c.isHistory x = true) :
    c.Call f (x :: seen) (c.historyDefault x).1 := by
  obtain ⟨hxs, hac⟩ := h.acyclic x hx hh
  obtain ⟨p, hp⟩ := c.hist_parent hwf (h.lt x hx) hh
  obtain ⟨-, hdesc, hnw⟩ := c.historyDefault_facts hwf (h.lt x hx) hh hp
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
    rcases hnw with ⟨rs, hd, -⟩ | ⟨-, hnh⟩
    · unfold defaultsAcyclic at hac
      rw [hd] at hac
      have := List.all_eq_true.1 hac y hy
      simp only [hyh, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact ⟨by simp [this.1.1, this.1.2], this.2⟩
    · simp [hnh y hy] at hyh

/-- What a call puts in for a history state of its list: what the record
restores for it, else the effective targets of its default. -/
theorem Call.effOne_hist {r : Record} {f : Nat} {seen ts : List Nat}
    (h : c.Call (f + 1) seen ts) {x : Nat} (hx : x ∈ ts) (hh : c.isHistory x = true) :
    c.effOne r f seen x = match r.restores x with
      | some held => held
      | none => c.effTargetsAux r f (x :: seen) (c.historyDefault x).1 := by
  simp [effOne, hh, (h.acyclic x hx hh).1]

theorem effOne_state {r : Record} {f : Nat} {seen : List Nat} {x : Nat}
    (hh : c.isHistory x = false) : c.effOne r f seen x = [x] := by
  simp [effOne, hh]

/-- `c.Eff r x y`: the target `x` stands for the state `y` under the record
`r`. A state stands for itself, a history state for what the record restores
for it, else for what its default stands for. It is `effTargets` without
fuel and without the history states met on the way (`Chart.mem_eff_iff`). -/
inductive Eff (r : Record) : Nat → Nat → Prop where
  | state {x : Nat} : c.isHistory x = false → Eff r x x
  | held {x y : Nat} {v : List Nat} :
      c.isHistory x = true → r.restores x = some v → y ∈ v → Eff r x y
  | default {x z y : Nat} : c.isHistory x = true → r.restores x = none →
      z ∈ (c.historyDefault x).1 → Eff r z y → Eff r x y

theorem Eff.of_state {r : Record} {x y : Nat} (h : c.Eff r x y) (hx : c.isHistory x = false) :
    y = x := by
  cases h <;> simp_all

theorem Eff.of_held {r : Record} {x y : Nat} {v : List Nat} (h : c.Eff r x y)
    (hx : c.isHistory x = true) (hv : r.restores x = some v) : y ∈ v := by
  cases h <;> simp_all

/-- **The effective targets are what the targets stand for**, for every call
of a well-formed chart: its fuel suffices and no history state comes back. -/
theorem mem_eff_iff (hwf : c.WF) {r : Record} {y : Nat} : ∀ {fuel : Nat} {seen ts : List Nat},
    c.Call fuel seen ts → (y ∈ c.effTargetsAux r fuel seen ts ↔ ∃ x ∈ ts, c.Eff r x y)
  | 0, _, _, h => by obtain ⟨f, hf⟩ := h.pos c hwf; cases hf
  | f + 1, seen, ts, h => by
    rw [c.mem_effTargetsAux]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    cases hh : c.isHistory x
    · rw [c.effOne_state hh, List.mem_singleton]
      exact ⟨fun e => by rw [e]; exact .state hh, fun e => e.of_state c hh⟩
    · rw [h.effOne_hist c hx hh]
      cases he : r.restores x with
      | some v => exact ⟨.held hh he, fun e => e.of_held c hh he⟩
      | none =>
        dsimp only
        rw [mem_eff_iff hwf (h.next c hwf hx hh)]
        exact ⟨fun ⟨z, hz, e⟩ => .default hh he hz e, fun e => by
          cases e with
          | state h' => simp [hh] at h'
          | held _ h' _ => simp [he] at h'
          | default _ _ hz e => exact ⟨_, hz, e⟩⟩

theorem mem_effTargets_iff (hwf : c.WF) {r : Record} {ts : List Nat} {y : Nat}
    (hl : ∀ x ∈ ts, x < c.size) : y ∈ c.effTargets r ts ↔ ∃ x ∈ ts, c.Eff r x y :=
  c.mem_eff_iff hwf (Call.top c hwf hl)

/-- Where a state of the effective targets comes from: a state of the list
that is not a history state, or a history state, below whose parent it
lies. -/
def Origin (x y : Nat) : Prop :=
  (c.isHistory x = false ∧ y = x) ∨
    (c.isHistory x = true ∧ ∃ p, c.parent x = some p ∧ c.isDescendant y p = true)

theorem origin_of_default (hwf : c.WF) {x z y p : Nat}
    (hl : x < c.size) (hh : c.isHistory x = true) (hp : c.parent x = some p)
    (hz : z ∈ (c.historyDefault x).1) (ho : c.Origin z y) : c.isDescendant y p = true := by
  have hzp := (c.historyDefault_facts hwf hl hh hp).2.1 z hz
  rcases ho with ⟨-, rfl⟩ | ⟨-, q, hq, hyq⟩
  · exact hzp
  · obtain ⟨q', hq', -, hu⟩ := c.isDescendant_iff_parent.1 hzp
    rw [hq] at hq'
    cases hq'
    exact c.desc_of_desc_under hyq hu

theorem Eff.facts (hwf : c.WF) {r : Record} (hr : c.RecordGood r) {x y : Nat} (h : c.Eff r x y)
    (hx : x < c.size) : y < c.size ∧ c.isHistory y = false ∧ c.Origin x y := by
  induction h with
  | state hh => exact ⟨hx, hh, Or.inl ⟨hh, rfl⟩⟩
  | held hh hv hy =>
    obtain ⟨-, p, hp, hheld⟩ := hr.held _ _ hv
    obtain ⟨h1, h2, h3⟩ := hheld _ hy
    exact ⟨h1, h2, Or.inr ⟨hh, p, hp, h3⟩⟩
  | default hh _ hz _ ih =>
    obtain ⟨p, hp⟩ := c.hist_parent hwf hx hh
    obtain ⟨h1, h2, ho⟩ := ih (c.lt_size_of_isDescendant
      ((c.historyDefault_facts hwf hx hh hp).2.1 _ hz))
    exact ⟨h1, h2, Or.inr ⟨hh, p, hp, c.origin_of_default hwf hx hh hp hz ho⟩⟩

/-- Every target stands for some state. -/
theorem exists_eff (hwf : c.WF) (r : Record) : ∀ {fuel : Nat} {seen ts : List Nat},
    c.Call fuel seen ts → ∀ x ∈ ts, ∃ y, c.Eff r x y
  | 0, _, _, h => by obtain ⟨f, hf⟩ := h.pos c hwf; cases hf
  | f + 1, _, _, h => fun x hx => by
    cases hh : c.isHistory x
    · exact ⟨x, .state hh⟩
    · cases he : r.restores x with
      | some v =>
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (restores_some he).2
        exact ⟨y, .held hh he hy⟩
      | none =>
        obtain ⟨p, hp⟩ := c.hist_parent hwf (h.lt x hx) hh
        obtain ⟨z, hz⟩ :=
          List.exists_mem_of_ne_nil _ (c.historyDefault_facts hwf (h.lt x hx) hh hp).1
        obtain ⟨y, hy⟩ := exists_eff hwf r (h.next c hwf hx hh) z hz
        exact ⟨y, .default hh he hz hy⟩

theorem eff_facts (hwf : c.WF) {r : Record} (hr : c.RecordGood r) :
    ∀ (fuel : Nat) (seen ts : List Nat), c.Call fuel seen ts →
      (∀ y ∈ c.effTargetsAux r fuel seen ts,
        y < c.size ∧ c.isHistory y = false ∧ ∃ x ∈ ts, c.Origin x y) ∧
      (∀ x ∈ ts, ∃ y ∈ c.effTargetsAux r fuel seen ts, c.Origin x y) := by
  intro fuel seen ts h
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, e⟩ := (c.mem_eff_iff hwf h).1 hy
    obtain ⟨h1, h2, h3⟩ := e.facts c hwf hr (h.lt x hx)
    exact ⟨h1, h2, x, hx, h3⟩
  · obtain ⟨y, e⟩ := c.exists_eff hwf r h x hx
    exact ⟨y, (c.mem_eff_iff hwf h).2 ⟨x, hx, e⟩, (e.facts c hwf hr (h.lt x hx)).2.2⟩

/-! ## What a default stands for -/

/-- When `S` leads from a target only to history states that hold nothing,
the target stands for what it does with an empty record. -/
theorem Eff.blank {r : Record} {S : Nat → Prop} (hS : ∀ x, S x → c.isHistory x = true →
      r.restores x = none ∧ ∀ z ∈ (c.historyDefault x).1, S z)
    {x y : Nat} (h : c.Eff r x y) (hx : S x) : c.Eff [] x y := by
  induction h with
  | state hh => exact .state hh
  | held hh hv _ => simp [(hS _ hx hh).1] at hv
  | default hh _ hz _ ih =>
    exact .default hh (by simp [Record.restores, Record.get?]) hz (ih ((hS _ hx hh).2 _ hz))

theorem mem_blankTargets (hwf : c.WF) {x y : Nat} (hx : x < c.size) :
    y ∈ c.blankTargets x ↔ c.Eff [] x y := by
  rw [blankTargets, c.mem_effTargets_iff hwf (by simpa using hx)]
  simp

/-- Where a history state holds nothing, and its parent is not active or its
default leads through its siblings only, it stands for `blankTargets`. -/
theorem blank_of_none (hwf : c.WF) {r : Record} (hs : c.Siblings r) {a p : Nat} {idle : Bool}
    (ha : c.isHistory a = true) (hp : c.parent a = some p) (hi : idle = true → c.Idle r p)
    (h : (idle || c.settled a) = true) (hn : r.restores a = none) {y : Nat} (hy : c.Eff r a y) :
    y ∈ c.blankTargets a := by
  rw [c.mem_blankTargets hwf (c.lt_size_of_isHistory ha)]
  have sib : ∀ {x}, c.isHistory x = true → c.parent x = some p → r.restores x = none :=
    fun hx hxp => (hs a _ ha hx (hp.trans hxp.symm)).none_iff.1 hn
  cases idle
  · -- The default leads through siblings.
    simp only [Bool.false_or] at h
    refine hy.blank c (S := fun x => c.isHistory x = true →
      c.parent x = some p ∧ ∃ n, c.settledAux n x = true) (fun x hx hh => ?_)
      fun _ => ⟨hp, _, h⟩
    obtain ⟨hxp, n, hn'⟩ := hx hh
    refine ⟨sib hh hxp, fun z hz hzh => ?_⟩
    cases n with
    | zero => cases hn'
    | succ n =>
      have := List.all_eq_true.1 hn' z hz
      simp only [hzh, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨this.1.trans hxp, n, this.2⟩
  · -- Nothing below the parent holds a record.
    refine hy.blank c (S := fun x => c.isHistory x = true →
      ∃ q, c.parent x = some q ∧ c.Under q p) (fun x hx hh => ?_)
      fun _ => ⟨p, hp, Under.refl c p⟩
    obtain ⟨q, hq, hqp⟩ := hx hh
    refine ⟨?_, fun z hz hzh => ?_⟩
    · rcases hqp with rfl | hqp
      · exact sib hh hq
      · exact (hi rfl a x q ha hp hh hq hqp).1 hn
    · have hd := (c.historyDefault_facts hwf (c.lt_size_of_isHistory hh) hh hq).2.1 z hz
      obtain ⟨q', hq', -, hu⟩ := c.isDescendant_iff_parent.1 hd
      exact ⟨q', hq', hu.trans c hqp⟩

/-! ## Targets that stand for states apart -/

theorem pairwise_mem' {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact Or.inl (h.1 b h2)
    · subst h2; exact Or.inr (h.1 a h1)
    · exact pairwise_mem' h.2 h1 h2 hne

theorem pairwise_mem {R : Nat → Nat → Prop} :
    ∀ {l : List Nat}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a :=
  pairwise_mem'

/-- Whatever two states `a` and `b` stand for, they are one or apart. -/
def PairApart (r : Record) (a b : Nat) : Prop :=
  ∀ y z, c.Eff r a y → c.Eff r b z → y ≠ z → c.Apart y z

theorem PairApart.symm {r : Record} {a b : Nat} (h : c.PairApart r a b) : c.PairApart r b a :=
  fun y z hy hz hne => (h z y hz hy (Ne.symm hne)).symm c

/-- What a history state's flag says of the record: its parent, and so each
state below that, is not active. -/
def Flag (r : Record) (idle : Bool) (a : Nat) : Prop :=
  idle = true → ∀ p, c.parent a = some p → ∀ q, c.Under q p → c.Idle r q

theorem Flag.idle {r : Record} {idle : Bool} {a p : Nat} (h : c.Flag r idle a)
    (hp : c.parent a = some p) : idle = true → c.Idle r p :=
  fun hi => h hi p hp p (Under.refl c p)

/-- A history state beside a state stands for that state or states apart
from it: each of its records holds the state, and its default leaves it
apart. -/
theorem beside_apart (hwf : c.WF) {r : Record} (hr : c.RecordGood r) (hs : c.Siblings r)
    {idle : Bool} {a b : Nat} (hi : c.Flag r idle a) (hb : c.beside idle a b = true) :
    c.isHistory a = true ∧ c.isHistory b = false ∧
      ∀ y, c.Eff r a y → y ≠ b → c.Apart y b := by
  simp only [beside, Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨hha, hbh⟩, hpb⟩, hset⟩, hdef⟩ := hb
  refine ⟨hha, hbh, fun y hy hne => ?_⟩
  split at hpb
  · cases hpb
  rename_i p hp
  simp only [Bool.and_eq_true] at hpb
  cases hra : r.restores a with
  | some held =>
    obtain ⟨cfg, q, hcfg, hq, hqc, hv⟩ := hr.fromCfg a held hra
    rw [hp] at hq
    cases hq
    have hbc := c.forced_mem hwf hcfg hqc hbh hpb.1
    have hbv : b ∈ held := by
      rw [hv, c.mem_recordOf_iff]
      refine ⟨hbc.1, ?_⟩
      split
      · rename_i hk
        exact ⟨by simpa [hk] using hpb.2, hbc.2⟩
      · rename_i hk
        simpa [hk] using hpb.2
    exact hr.compat a held hra y (hy.of_held c hha hra) b hbv hne
  | none =>
    exact c.allApart_iff.1 hdef y (c.blank_of_none hwf hs hha hp (hi.idle c hp) hset hra hy)
      b (by simp) hne

theorem mem_standsFor (hwf : c.WF) {r : Record} (hr : c.RecordGood r) (hs : c.Siblings r)
    {idle : Bool} {b : Nat} (hi : c.Flag r idle b) (hb : c.isHistory b = true)
    (hset : (idle || c.settled b) = true) {y : Nat} (hy : c.Eff r b y) : y ∈ c.standsFor b := by
  obtain ⟨q, hq⟩ := c.hist_parent hwf (c.lt_size_of_isHistory hb) hb
  simp only [standsFor, hq, List.mem_append]
  cases hrb : r.restores b with
  | none => exact Or.inr (c.blank_of_none hwf hs hb hq (hi.idle c hq) hset hrb hy)
  | some held =>
    obtain ⟨cfg, q', hcfg, hq', -, hv⟩ := hr.fromCfg b held hrb
    rw [hq] at hq'
    cases hq'
    have := hy.of_held c hb hrb
    rw [hv, c.mem_recordOf_iff] at this
    obtain ⟨hyc, hyk⟩ := this
    left
    split at hyk
    · rename_i hk
      simp [hk, (hcfg.states y hyc).1, hyk]
    · rename_i hk
      simp [hk, c.mem_childStates_iff hwf, hyk, (hcfg.states y hyc).2]

theorem recordsAtomic_spec (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {a p : Nat}
    (hp : c.parent a = some p) (h : c.recordsAtomic a = true) :
    ∀ y ∈ c.recordOf cfg p a, y ∈ cfg ∧ c.isAtomic y = true := by
  intro y hy
  rw [c.mem_recordOf_iff] at hy
  refine ⟨hy.1, ?_⟩
  by_cases hk : c.kind a = .history .deep
  · simp only [hk, ite_true] at hy
    exact hy.2.1
  · simp only [hk, ite_false] at hy
    simp only [recordsAtomic, hp, Bool.or_eq_true, beq_iff_eq, hk, false_or,
      List.all_eq_true] at h
    exact h y ((c.mem_childStates_iff hwf).2 ⟨hy.2, (hcfg.states y hy.1).2⟩)

/-- Two history states whose records agree stand for states apart when they
record one and the same, or atomic states only, and their defaults enter
states apart. -/
theorem agree_apart (hwf : c.WF) {r : Record} (hr : c.RecordGood r) (hs : c.Siblings r)
    {ia ib : Bool} {a b : Nat} (hia : c.Flag r ia a) (hib : c.Flag r ib b)
    (hha : c.isHistory a = true) (hhb : c.isHistory b = true) (hag : c.Agree r a b)
    (hsa : (ia || c.settled a) = true) (hsb : (ib || c.settled b) = true)
    (hk : (c.kind a = c.kind b ∧ c.parent a = c.parent b) ∨
      (c.recordsAtomic a = true ∧ c.recordsAtomic b = true))
    (hd : c.allApart (c.blankTargets a) (c.blankTargets b) = true) : c.PairApart r a b := by
  intro y z hy hz hne
  rcases hag with ⟨hra, hrb⟩ | ⟨cfg, p, q, hcfg, hp, hq, -, hra, hrb⟩
  · obtain ⟨p, hp⟩ := c.hist_parent hwf (c.lt_size_of_isHistory hha) hha
    obtain ⟨q, hq⟩ := c.hist_parent hwf (c.lt_size_of_isHistory hhb) hhb
    exact c.allApart_iff.1 hd y (c.blank_of_none hwf hs hha hp (hia.idle c hp) hsa hra hy)
      z (c.blank_of_none hwf hs hhb hq (hib.idle c hq) hsb hrb hz) hne
  · have hy' := hy.of_held c hha hra
    have hz' := hz.of_held c hhb hrb
    rcases hk with ⟨hk, hpq⟩ | ⟨hka, hkb⟩
    · rw [← hr.coherent a b hha hhb hpq hk, hra] at hrb
      exact hr.compat a _ hra y hy' z (Option.some.inj hrb ▸ hz') hne
    · obtain ⟨y1, y2⟩ := c.recordsAtomic_spec hwf hcfg hp hka y hy'
      obtain ⟨z1, z2⟩ := c.recordsAtomic_spec hwf hcfg hq hkb z hz'
      exact hcfg.apart_atomic hwf y1 z1 y2 z2 hne

theorem leansOn_apart (hwf : c.WF) {r : Record} (hr : c.RecordGood r) (hs : c.Siblings r)
    {ia ib : Bool} {a b : Nat} (hia : c.Flag r ia a) (hib : c.Flag r ib b)
    (h : c.leansOn ia ib a b = true) : c.PairApart r a b := by
  simp only [leansOn, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨rfl, h⟩
  · obtain ⟨-, hb, hap⟩ := c.beside_apart hwf hr hs hia h
    intro y z hy hz hne
    cases hz.of_state c hb
    exact hap y hy hne
  · simp only [covers, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hb, hset⟩, hall⟩ := h
    intro y z hy hz hne
    exact (c.beside_apart hwf hr hs hia
      (hall z (c.mem_standsFor hwf hr hs hib hb hset hz))).2.2 y hy hne
  · obtain ⟨p, q, hha, hhb, hp, hq, hf⟩ := c.nestPair_nested h
    simp only [nestPair, Bool.and_eq_true, beq_iff_eq] at h
    have hqp := c.forced_desc hwf hf
    refine c.agree_apart hwf hr hs (ia := true) (ib := true) hia (fun _ q' hq' w hw => ?_) hha hhb
      ((hia rfl p hp p (Under.refl c p) a b q hha hp hhb hq hqp).2 hf) rfl rfl
      (Or.inr ⟨by simp [recordsAtomic, h.1.1.1.2], h.1.2⟩) h.2
    -- What is below the inner parent is below the outer one.
    rw [hq] at hq'
    cases hq'
    exact hia rfl p hp w (hw.trans c (Or.inr hqp))

/-- Two members of a list, equal or not, stand for states apart. -/
theorem pair_of_list {r : Record} {l : List Nat} (hp : l.Pairwise (c.PairApart r))
    (hself : ∀ a ∈ l, c.PairApart r a a) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) :
    c.PairApart r a b := by
  by_cases hab : a = b
  · exact hab ▸ hself a ha
  · rcases pairwise_mem hp ha hb hab with h | h
    · exact h
    · exact h.symm c

/-- Two targets that stand for states apart: a `Chart.specPair` that is a
`Chart.separatedPair`, each flag saying that a parent is not active. -/
theorem separatedPair_apart (hwf : c.WF) {r : Record} (hr : c.RecordGood r)
    (hs : c.Siblings r) {ia ib : Bool} {a b : Nat} (hla : a < c.size) (hlb : b < c.size)
    (hia : c.Flag r ia a) (hib : c.Flag r ib b) (hsp : c.specPair a b = true)
    (h : c.separatedPair ia ib a b = true) : c.PairApart r a b := by
  simp only [separatedPair, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · -- Two states that are not history states.
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    intro y z hy hz _
    cases hy.of_state c h.1
    cases hz.of_state c h.2
    simp only [specPair, h.1, h.2, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
      Bool.false_or] at hsp
    exact ⟨hsp.1.1.1, hsp.1.1.2, hsp.2⟩
  · -- Anchors apart.
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have under : ∀ {x y}, x < c.size → c.Eff r x y → c.Under y (c.anchor x) := by
      intro x y hx e
      rcases (e.facts c hwf hr hx).2.2 with ⟨hxh, rfl⟩ | ⟨hxh, p, hp, hyp⟩
      · simp [anchor, hxh, Under.refl]
      · simp only [anchor, hxh, ite_true, hp, Option.getD_some]
        exact Or.inr hyp
    exact fun y z hy hz _ =>
      (((c.apart_iff).1 h.2).under c h.1 (under hla hy) (under hlb hz)).2
  · -- Twins.
    simp only [twins, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hha, hhb⟩, hpar⟩, hk⟩, hset⟩, hd⟩ := h
    refine c.agree_apart hwf hr hs hia hib hha hhb (hs a b hha hhb hpar) ?_ ?_
      (hk.imp_left fun hk => ⟨hk, hpar⟩) hd
    · rcases hset with h | h <;> simp [h.1]
    · rcases hset with h | h <;> simp [h.2]
  · exact c.leansOn_apart hwf hr hs hia hib h
  · exact (c.leansOn_apart hwf hr hs hib hia h).symm c

/-- The targets of a written list whose pairs `R` judges stand for states
apart, where `R` admits only separated pairs whose flags hold. -/
theorem list_apart (hwf : c.WF) {r : Record} (hr : c.RecordGood r) (hs : c.Siblings r)
    {l : List Nat} (hl : c.targetList l = true) (fa : Nat → Bool)
    (hf : ∀ a ∈ l, c.Flag r (fa a) a)
    (hp : allPairs (fun a b => c.separatedPair (fa a) (fa b) a b) l = true) :
    l.Pairwise (c.PairApart r) := by
  have hlt := fun x hx => c.targetList_lt (x := x) hl hx
  simp only [targetList, Bool.and_eq_true] at hl
  have h2 := (c.spec_pairwise hl.2).imp₂ (fun _ _ h1 h2 => And.intro h1 h2) (allPairs_pairwise hp)
  exact h2.imp_of_mem fun {a b} ha hb h =>
    c.separatedPair_apart hwf hr hs (hlt a ha) (hlt b hb) (hf a ha) (hf b hb) h.1 h.2

/-- A state that `s` `brings` is in every legal configuration that holds `s`. -/
theorem brings_mem (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {s b : Nat} (hs : s ∈ cfg)
    (h : c.brings s b = true) : b ∈ cfg := by
  simp only [brings, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨hb, z, hz, h⟩ := h
  have hzc : z ∈ cfg := by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hs
    · exact hcfg.ancestor hs hz
  rcases h with rfl | h
  · exact hzc
  · exact (c.forced_mem hwf hcfg hzc hb h).1

theorem recordsAtomicFrom_spec (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {s a p : Nat}
    (hs : s ∈ cfg) (hp : c.parent a = some p) (hpc : p ∈ cfg)
    (h : c.recordsAtomicFrom s a = true) :
    ∀ y ∈ c.recordOf cfg p a, y ∈ cfg ∧ c.isAtomic y = true := by
  simp only [recordsAtomicFrom, hp, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨hc, x, hx, hxa, hb⟩
  · exact c.recordsAtomic_spec hwf hcfg hp h
  by_cases hk : c.kind a = .history .deep
  · exact c.recordsAtomic_spec hwf hcfg hp (by simp [recordsAtomic, hk])
  intro y hy
  simp only [mem_recordOf_iff, hk, ite_false] at hy
  obtain ⟨z, -, -, hz⟩ := hcfg.compound p hpc hc
  have hys := (c.mem_childStates_iff hwf).2 ⟨hy.2, (hcfg.states y hy.1).2⟩
  rw [hz y hys hy.1, ← hz x hx (c.brings_mem hwf hcfg hs hb)]
  exact ⟨c.brings_mem hwf hcfg hs hb, hxa⟩

/-- What an entry after the exits of a configuration reads: the parent of a
history state of the list `l` that the transition `t` `exits` was recorded
from `cfg`, which holds the source. -/
def Exited (r : Record) (cfg : List Nat) (t : Transition) (l : List Nat) : Prop :=
  t.source ∈ cfg ∧ ∀ a ∈ l, c.leaves t a = true → c.isHistory a = true →
    ∀ p, c.parent a = some p → p ∈ cfg → r.restores a = some (c.recordOf cfg p a)

theorem Exited.record (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {r : Record}
    {t : Transition} {l : List Nat} (h : c.Exited r cfg t l) {a : Nat} (ha : a ∈ l)
    (he : c.exits t a = true) :
    c.isHistory a = true ∧ ∃ p, c.parent a = some p ∧ p ∈ cfg ∧
      r.restores a = some (c.recordOf cfg p a) := by
  simp only [exits, Bool.and_eq_true] at he
  obtain ⟨⟨hh, hl⟩, hb⟩ := he
  split at hb
  · cases hb
  · rename_i p hp
    have hpc := c.brings_mem hwf hcfg h.1 hb
    exact ⟨hh, p, hp, hpc, h.2 a ha hl hh p hp hpc⟩

/-- An `exitPair` stands for states of one legal configuration that are
apart. -/
theorem exitPair_apart (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {r : Record}
    (hr : c.RecordGood r) {t : Transition} {l : List Nat} (hex : c.Exited r cfg t l) {a b : Nat}
    (ha : a ∈ l) (hb : b ∈ l) (h : c.exitPair t a b = true) : c.PairApart r a b := by
  simp only [exitPair, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨hea, h⟩ := h
  obtain ⟨hha, p, hp, hpc, hra⟩ := hex.record c hwf hcfg ha hea
  intro y z hy hz hne
  have hy' := hy.of_held c hha hra
  rcases h with ⟨heb, h⟩ | ⟨hbr, h⟩
  · obtain ⟨hhb, q, hq, hqc, hrb⟩ := hex.record c hwf hcfg hb heb
    have hz' := hz.of_held c hhb hrb
    rcases h with ⟨hk, hpq⟩ | ⟨hka, hkb⟩
    · rw [← hr.coherent a b hha hhb hpq hk, hra] at hrb
      exact hr.compat a _ hra y hy' z (Option.some.inj hrb ▸ hz') hne
    · obtain ⟨y1, y2⟩ := c.recordsAtomicFrom_spec hwf hcfg hex.1 hp hpc hka y hy'
      obtain ⟨z1, z2⟩ := c.recordsAtomicFrom_spec hwf hcfg hex.1 hq hqc hkb z hz'
      exact hcfg.apart_atomic hwf y1 z1 y2 z2 hne
  · have hbc := c.brings_mem hwf hcfg hex.1 hbr
    cases hz.of_state c (hcfg.states b hbc).2
    rcases h with ⟨hka, hba⟩ | ⟨hk, hpb⟩
    · obtain ⟨y1, y2⟩ := c.recordsAtomicFrom_spec hwf hcfg hex.1 hp hpc hka y hy'
      exact hcfg.apart_atomic hwf y1 hbc y2 hba hne
    · exact hr.compat a _ hra y hy' b (c.mem_recordOf_iff.2 ⟨hbc, by simp [hk, hpb, hp]⟩) hne

theorem flag_false (r : Record) (a : Nat) : c.Flag r false a := fun h => nomatch h

/-- The states one history state stands for are apart when its parent is not
active or it is `settled`. -/
theorem blank_apart (hwf : c.WF) (hent : c.EntrySeparated) {r : Record} (hr : c.RecordGood r)
    (hs : c.Siblings r) {a : Nat} (hl : a < c.size) {idle : Bool} (hi : c.Flag r idle a)
    (h : (idle || c.settled a) = true) : c.PairApart r a a := by
  intro y z hy hz hne
  cases hh : c.isHistory a
  · exact absurd ((hy.of_state c hh).trans (hz.of_state c hh).symm) hne
  · cases hra : r.restores a with
    | some held => exact hr.compat a held hra y (hy.of_held c hh hra) z (hz.of_held c hh hra) hne
    | none =>
      obtain ⟨p, hp⟩ := c.hist_parent hwf hl hh
      have hb := fun {x} => c.blank_of_none hwf hs (y := x) hh hp
        (hi.idle c hp) h hra
      exact c.allApart_iff.1 (hent.2 a hl).2 y (hb hy) z (hb hz) hne

/-- The states a `free` target stands for are apart, whatever is active. -/
theorem free_apart (hwf : c.WF) (hent : c.EntrySeparated) {r : Record} (hr : c.RecordGood r)
    (hs : c.Siblings r) : ∀ (n a : Nat), a < c.size →
      (!c.isHistory a || c.freeAux n a) = true → c.PairApart r a a := by
  intro n
  induction n with
  | zero =>
    intro a _ h y z hy hz hne
    have hh : c.isHistory a = false := by simpa [freeAux] using h
    exact absurd ((hy.of_state c hh).trans (hz.of_state c hh).symm) hne
  | succ n ih =>
    intro a hl h
    cases hh : c.isHistory a
    · exact fun y z hy hz hne =>
        absurd ((hy.of_state c hh).trans (hz.of_state c hh).symm) hne
    simp only [hh, freeAux, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      List.all_eq_true] at h
    by_cases hset : c.settled a = true
    · exact c.blank_apart hwf hent hr hs hl (c.flag_false r a) (by simp [hset])
    obtain ⟨hall, hpairs⟩ := h.resolve_left hset
    intro y z hy hz hne
    cases hra : r.restores a with
    | some held => exact hr.compat a held hra y (hy.of_held c hh hra) z (hz.of_held c hh hra) hne
    | none =>
      obtain ⟨p, hp⟩ := c.hist_parent hwf hl hh
      obtain ⟨-, hdesc, hw⟩ := c.historyDefault_facts hwf hl hh hp
      rcases hw with ⟨-, -, htl⟩ | ⟨-, hnh⟩
      · cases hy with
        | state h' => simp [hh] at h'
        | held _ h' _ => simp [hra] at h'
        | default _ _ hu ey =>
          cases hz with
          | state h' => simp [hh] at h'
          | held _ h' _ => simp [hra] at h'
          | default _ _ hv ez =>
            exact c.pair_of_list (c.list_apart hwf hr hs htl (fun _ => false)
                (fun x _ => c.flag_false r x) hpairs)
              (fun x hx => ih x (c.lt_size_of_isDescendant (hdesc x hx))
                (by simpa only [Bool.or_eq_true] using hall x hx)) hu hv y z ey ez hne
      · exact absurd (by
          simp only [settled, settledAux, List.all_eq_true]
          exact fun x hx => by simp [hnh x hx]) hset

/-- **The effective targets of a list are apart** when what its targets stand
for is. -/
theorem effTargets_compat (hwf : c.WF) {r : Record} {l : List Nat} (hl : ∀ x ∈ l, x < c.size)
    (hp : l.Pairwise (c.PairApart r)) (hself : ∀ a ∈ l, c.PairApart r a a) :
    c.Compatible (c.effTargets r l) := by
  intro y hy z hz hne
  obtain ⟨a, ha, ey⟩ := (c.mem_effTargets_iff hwf hl).1 hy
  obtain ⟨b, hb, ez⟩ := (c.mem_effTargets_iff hwf hl).1 hz
  exact c.pair_of_list hp hself ha hb y z ey ez hne

theorem inside_trans {x y : Nat} {d : Dom} (hxy : c.isDescendant x y = true)
    (hy : c.inside y d = true) : c.inside x d = true := by
  cases d with
  | root => rfl
  | state b => exact c.isDescendant_trans hxy hy

theorem inside_of_under {x y : Nat} {d : Dom} (hxy : c.Under x y)
    (hy : c.inside y d = true) : c.inside x d = true := by
  rcases hxy with rfl | hxy
  · exact hy
  · exact c.inside_trans hxy hy

/-- The flag of a history state holds when its parent lies inside a domain
whose inside is not active. -/
theorem NestBelow.flag {c : Chart} {r : Record} {d : Dom} (h : c.NestBelow r d) {a : Nat}
    {idle : Bool} (hin : idle = true → ∀ p, c.parent a = some p → c.inside p d = true) :
    c.Flag r idle a :=
  fun hi p hp q hq => h.2 q (c.inside_of_under hq (hin hi p hp))

/-- The effective targets of the initial list of a state are apart, when the
parents of its states lie inside a domain whose inside is not active. -/
theorem initial_compat (hwf : c.WF) (hent : c.EntrySeparated) {r : Record}
    (hr : c.RecordGood r) {d : Dom} (hnb : c.NestBelow r d) {s : Nat} (hs : s < c.size)
    (hl : c.targetList (c.st s).initial = true)
    (hin : ∀ x ∈ (c.st s).initial, ∀ p, c.parent x = some p → c.inside p d = true) :
    c.Compatible (c.effTargets r (c.st s).initial) := by
  have flag := fun a ha => hnb.flag (idle := true) fun _ => hin a ha
  exact c.effTargets_compat hwf (fun x hx => c.targetList_lt hl hx)
    (c.list_apart hwf hr hnb.1 hl (fun _ => true) flag (hent.2 s hs).1)
    fun a ha => c.blank_apart hwf hent hr hnb.1 (c.targetList_lt hl ha) (flag a ha) rfl

/-- The effective targets of a transition are apart, when the parent of each
target it `leaves` lies inside a domain whose inside is not active, and the
record of each parent it left was taken from a legal configuration that
holds the source. -/
theorem row_compat (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record}
    (hr : c.RecordGood r) {d : Dom} (hnb : c.NestBelow r d) {i : Nat} (hi : i < c.tsize)
    (hl : c.targetList (c.tr i).targets = true)
    (hin : ∀ x ∈ (c.tr i).targets, c.leaves (c.tr i) x = true →
      ∀ p, c.parent x = some p → c.inside p d = true)
    {cfg : List Nat} (hcfg : c.Legal cfg) (hex : c.Exited r cfg (c.tr i) (c.tr i).targets) :
    c.Compatible (c.effTargets r (c.tr i).targets) := by
  have flag := fun a ha => hnb.flag (idle := c.leaves (c.tr i) a) (hin a ha)
  have hlt := fun x hx => c.targetList_lt (x := x) hl hx
  have hspec : c.spec (c.tr i).targets = true := by
    simp only [targetList, Bool.and_eq_true] at hl
    exact hl.2
  have hpairs := (c.spec_pairwise hspec).imp₂ (fun _ _ h1 h2 => And.intro h1 h2)
    (allPairs_pairwise (hsep.2.2 i hi).1)
  refine c.effTargets_compat hwf hlt (hpairs.imp_of_mem fun {a b} ha hb h => ?_) fun a ha => ?_
  · obtain ⟨h1, h2⟩ := h
    simp only [rowPair, Bool.or_eq_true] at h2
    rcases h2 with (h2 | h2) | h2
    · exact c.separatedPair_apart hwf hr hnb.1 (hlt a ha) (hlt b hb) (flag a ha) (flag b hb) h1 h2
    · exact c.exitPair_apart hwf hcfg hr hex ha hb h2
    · exact (c.exitPair_apart hwf hcfg hr hex hb ha h2).symm c
  have h := List.all_eq_true.1 (hsep.2.2 i hi).2 a ha
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact c.blank_apart hwf hsep.entry hr hnb.1 (hlt a ha) (flag a ha) (by simp [h])
  · exact c.free_apart hwf hsep.entry hr hnb.1 _ a (hlt a ha) h

/-- **The effective targets of a list that is not empty are not empty.** -/
theorem eff_ne_nil (hwf : c.WF) {r : Record} {fuel : Nat} {seen ts : List Nat}
    (h : c.Call fuel seen ts) (hne : ts ≠ []) : c.effTargetsAux r fuel seen ts ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨y, e⟩ := c.exists_eff hwf r h x hx
  exact List.ne_nil_of_mem ((c.mem_eff_iff hwf h).2 ⟨x, hx, e⟩)

/-- **The effective targets after a change of record.** Suppose the record
changes only for history states whose parent's subtree lies inside a set
whenever it meets the set. Then every effective target that lay in the set
still does. -/
theorem eff_change (hwf : c.WF) {r0 r1 : Record}
    (hr0 : c.RecordGood r0) (hr1 : c.RecordGood r1) (P : Nat → Prop)
    (hP : ∀ h p, c.isHistory h = true → c.parent h = some p → r1.restores h ≠ r0.restores h →
      (∃ y, c.isDescendant y p = true ∧ P y) → ∀ y, c.isDescendant y p = true → P y)
    {fuel : Nat} {seen ts : List Nat} (h : c.Call fuel seen ts)
    (hold : ∀ y ∈ c.effTargetsAux r0 fuel seen ts, P y) :
    ∀ y ∈ c.effTargetsAux r1 fuel seen ts, P y := by
  intro y hy
  obtain ⟨x, hx, e⟩ := (c.mem_eff_iff hwf h).1 hy
  -- Where the record changed, the parent's subtree meets the set.
  have moved : ∀ {x y : Nat}, x < c.size → c.isHistory x = true →
      r1.restores x ≠ r0.restores x → c.Eff r1 x y → (∀ z, c.Eff r0 x z → P z) → P y := by
    intro x y hl hh hch e hold
    have below : ∀ {r z}, c.RecordGood r → c.Eff r x z → ∃ p, c.parent x = some p ∧
        c.isDescendant z p = true := fun hr e => by
      rcases (e.facts c hwf hr hl).2.2 with ⟨hn, -⟩ | ⟨-, ho⟩
      · simp [hh] at hn
      · exact ho
    obtain ⟨z, ez⟩ := c.exists_eff hwf r0
      (Call.top c hwf (ts := [x]) fun w hw => List.mem_singleton.1 hw ▸ hl) x (by simp)
    obtain ⟨p, hp, hz⟩ := below hr0 ez
    obtain ⟨q, hq, hy⟩ := below hr1 e
    rw [hp] at hq
    cases hq
    exact hP x p hh hp hch ⟨z, hz, hold z ez⟩ y hy
  have hxl := h.lt x hx
  have hold' : ∀ z, c.Eff r0 x z → P z := fun z ez =>
    hold z ((c.mem_eff_iff hwf h).2 ⟨x, hx, ez⟩)
  clear hx hy
  induction e with
  | state hh => exact hold' _ (.state hh)
  | @held x _ _ hh hv hy =>
    by_cases hch : r1.restores x = r0.restores x
    · exact hold' _ (.held hh (hch ▸ hv) hy)
    · exact moved hxl hh hch (.held hh hv hy) hold'
  | @default x _ _ hh hn hz e ih =>
    by_cases hch : r1.restores x = r0.restores x
    · obtain ⟨p, hp⟩ := c.hist_parent hwf hxl hh
      exact ih (c.lt_size_of_isDescendant ((c.historyDefault_facts hwf hxl hh hp).2.1 _ hz))
        fun w ew => hold' w (.default hh (hch ▸ hn) hz ew)
    · exact moved hxl hh hch (.default hh hn hz e) hold'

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
