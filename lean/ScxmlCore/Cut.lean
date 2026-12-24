import ScxmlCore.Project

/-!
# A part cut out of a chart

`Chart.cut J q fid` is the state `q` of the chart `J` with everything below
it, as a chart of its own, and one more top-level state: the final state
`fid`. A transition of the part that `Chart.staysIn` the part keeps its
targets. One that leaves it goes to `fid`, so that the part shows where the
chart would leave it, and a transition that leaves still takes part in the
selection.

`Chart.cut_wf` proves the part well formed when the chart is.
`Chart.cut_shadow` says that every pair of the chart has a pair of the part
that is what the part sees of it (`Chart.seen`), and `Chart.cut_drive` that
while no transition crosses the boundary the two stay together, microstep by
microstep. `README.md` says what follows for a fault found in a part, and
`ScxmlCore/Examples.lean` holds a chart for each kind of fault that no part
shows.
-/

namespace ScxmlCore

/-- The default of a history state, moved back by `k`. -/
def HistoryDefault.back (k : Nat) : HistoryDefault → HistoryDefault
  | .written ts rs => .written (ts.map (· - k)) rs
  | .parentsDefault => .parentsDefault

namespace Chart

/-- The number of states of the subtree of `q`: they start at `q`, and end
before the first state that is not below it. -/
def span (J : Chart) (q : Nat) : Nat :=
  ((List.range (J.size - q)).takeWhile (fun i => i == 0 || J.isDescendant (i + q) q)).length

/-- Whether the state `x` is `q` or below it. -/
def within (J : Chart) (q x : Nat) : Bool := decide (q ≤ x ∧ x < q + J.span q)

instance (J : Chart) (t : Transition) (z : Nat) : Decidable (J.StaysBelow t z) := by
  unfold StaysBelow
  infer_instance

/-- Whether the transition `t` of the chart does not cross the boundary of
the part `q`: it has no target, or some compound state that does not hold
`q` holds all its targets and its source, or is its source when the
transition is internal. Then its domain lies wholly in the part, or wholly
outside it, whatever is recorded. -/
def staysIn (J : Chart) (q t : Nat) : Bool :=
  (J.tr t).targets.isEmpty ||
    (List.range J.size).any (fun z => decide (J.StaysBelow (J.tr t) z) && !J.isDescendant q z)

/-- The transitions of the part, in the order of the table. -/
def cutTable (J : Chart) (q : Nat) : List Nat :=
  (List.range J.tsize).filter (fun t => J.within q (J.tr t).source)

/-- The state `q` of `J` and what is below it as a chart, with the final
state `fid`, the target of every transition that leaves the part. -/
def cut (J : Chart) (q : Nat) (fid : String) : Chart :=
  { initial := [0]
    states := ((List.range (J.span q)).map (fun s =>
        let st := J.st (s + q)
        ({ st with
          parent := if s = 0 then none else st.parent.map (· - q)
          children := st.children.map (· - q)
          initial := st.initial.map (· - q)
          transitions := st.transitions.map (J.cutTable q).idxOf
          historyDefault := st.historyDefault.map (HistoryDefault.back q) } : State)) ++
      [({ id := fid, kind := .final } : State)]).toArray
    transitions := ((J.cutTable q).map (fun t =>
      let tr := J.tr t
      { tr with
        source := tr.source - q
        targets := if J.staysIn q t then tr.targets.map (· - q) else [J.span q] })).toArray }

variable {J : Chart} {q : Nat} {fid : String}

/-- `takeWhile` stops at the first element that fails the test. -/
theorem takeWhile_length {p : Nat → Bool} : ∀ l : List Nat,
    (∀ i x, i < (l.takeWhile p).length → l[i]? = some x → p x = true) ∧
      ∀ x, l[(l.takeWhile p).length]? = some x → p x = false
  | [] => by simp
  | a :: l => by
    obtain ⟨h1, h2⟩ := takeWhile_length (p := p) l
    rw [List.takeWhile_cons]
    cases ha : p a
    · simp [ha]
    · refine ⟨fun i x hi hx => ?_, fun x hx => h2 x (by simpa using hx)⟩
      cases i with
      | zero => simp_all
      | succ i => exact h1 i x (by simpa using hi) (by simpa using hx)

theorem span_pos (hq : q < J.size) : 0 < J.span q := by
  unfold span
  obtain ⟨m, hm⟩ : ∃ m, J.size - q = m + 1 := ⟨J.size - q - 1, by omega⟩
  rw [hm, List.range_succ_eq_map, List.takeWhile_cons]
  simp

theorem span_le : J.span q ≤ J.size - q := by
  have := (List.takeWhile_sublist (l := List.range (J.size - q))
    (fun i => i == 0 || J.isDescendant (i + q) q)).length_le
  simpa [span] using this

/-- The part is `q` and what lies below it. -/
theorem within_iff (hJ : J.WF) (hq : q < J.size) {x : Nat} :
    J.within q x = true ↔ x = q ∨ J.isDescendant x q = true := by
  have hle := J.span_le (q := q)
  have hpos := span_pos hq
  simp only [within, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : x = q
    · exact Or.inl h
    · right
      have hp := (takeWhile_length (List.range (J.size - q))).1 (x - q) (x - q)
        (show x - q < J.span q by omega) (List.getElem?_range (by omega))
      rw [show x - q + q = x by omega] at hp
      have h0 : (x - q == 0) = false := by simp; omega
      simpa [h0] using hp
  · rintro (rfl | h)
    · omega
    · have h1 := J.lt_of_isDescendant h
      have hx := J.lt_size_of_isDescendant h
      refine ⟨by omega, Nat.lt_of_not_le fun hge => ?_⟩
      -- The first state after the interval would be below `q` too.
      have hnot := (takeWhile_length (p := fun i => i == 0 || J.isDescendant (i + q) q)
        (List.range (J.size - q))).2 (J.span q)
        (List.getElem?_range (show J.span q < J.size - q by omega))
      simp only [Bool.or_eq_false_iff] at hnot
      refine absurd ?_ (Bool.eq_false_iff.1 hnot.2)
      by_cases he : J.span q + q = x
      · rw [he]; exact h
      · exact hJ.preOrder q x _ h (by omega) (by omega)

/-! ## The part sits in the chart -/

theorem cut_size : (J.cut q fid).size = J.span q + 1 := by
  simp [cut, size]

theorem cut_tsize : (J.cut q fid).tsize = (J.cutTable q).length := by
  simp [cut, tsize]

theorem cut_st {s : Nat} (hs : s < J.span q) : (J.cut q fid).st s =
    { J.st (s + q) with
      parent := if s = 0 then none else (J.st (s + q)).parent.map (· - q)
      children := (J.st (s + q)).children.map (· - q)
      initial := (J.st (s + q)).initial.map (· - q)
      transitions := (J.st (s + q)).transitions.map (J.cutTable q).idxOf
      historyDefault := (J.st (s + q)).historyDefault.map (HistoryDefault.back q) } := by
  simp [cut, st, Array.getD_eq_getD_getElem?, List.getElem?_append_left, hs]

theorem cut_final : (J.cut q fid).st (J.span q) = { id := fid, kind := .final } := by
  simp [cut, st, Array.getD_eq_getD_getElem?]

/-- The transition of `J` that stands at `t` in the part. -/
def cutTr (J : Chart) (q t : Nat) : Nat := (J.cutTable q).getD t 0

theorem cut_tr {t : Nat} (ht : t < (J.cutTable q).length) : (J.cut q fid).tr t =
    { J.tr (J.cutTr q t) with
      source := (J.tr (J.cutTr q t)).source - q
      targets := if J.staysIn q (J.cutTr q t) then (J.tr (J.cutTr q t)).targets.map (· - q)
        else [J.span q] } := by
  simp [cut, tr, cutTr, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, ht]

theorem cutTr_mem {t : Nat} (ht : t < (J.cutTable q).length) :
    J.cutTr q t < J.tsize ∧ J.within q (J.tr (J.cutTr q t)).source = true := by
  have : J.cutTr q t ∈ J.cutTable q := by
    simp [cutTr, List.getD_eq_getElem?_getD, ht]
  simpa [cutTable] using this

theorem cutTable_sorted : (J.cutTable q).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem cutTr_lt {a b : Nat} (hab : a < b) (hb : b < (J.cutTable q).length) :
    J.cutTr q a < J.cutTr q b := by
  have := List.pairwise_iff_getElem.1 (J.cutTable_sorted (q := q)) a b (by omega) hb hab
  simpa [cutTr, List.getD_eq_getElem?_getD, hb, Nat.lt_trans hab hb] using this

theorem cutTr_idxOf {t : Nat} (ht : t ∈ J.cutTable q) :
    (J.cutTable q).idxOf t < (J.cutTable q).length ∧ J.cutTr q ((J.cutTable q).idxOf t) = t := by
  have h := List.idxOf_lt_length_iff.2 ht
  refine ⟨h, ?_⟩
  simp [cutTr, List.getD_eq_getElem?_getD, h]

theorem map_back {l : List Nat} (h : ∀ x ∈ l, q ≤ x) : (l.map (· - q)).map (· + q) = l := by
  rw [List.map_map]
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id l)
  have := h x hx
  simp only [Function.comp, id]
  omega

/-- What a state of the part names lies in the part. -/
theorem named_within (hJ : J.WF) (hq : q < J.size) (hh : J.isHistory q = false) {s : Nat}
    (hs : J.within q s = true) :
    (∀ x ∈ (J.st s).children, J.within q x = true) ∧
      (∀ x ∈ (J.st s).initial, J.within q x = true) ∧
      ∀ x ∈ J.writtenTargets s, J.within q x = true := by
  have hs' := (within_iff hJ hq).1 hs
  have below : ∀ x, J.isDescendant x s = true → J.within q x = true := fun x hx =>
    (within_iff hJ hq).2 (Or.inr (hs'.elim (· ▸ hx) (J.isDescendant_trans hx)))
  have hsl : s < J.size := hs'.elim (· ▸ hq) J.lt_size_of_isDescendant
  refine ⟨fun x hx => below x ?_, fun x hx => below x ?_, fun x hx => ?_⟩
  · exact J.isDescendant_of_parent hJ (J.child_facts hJ hsl hx).2.2
  · by_cases hc : J.isCompound s = true
    · exact (J.compound_facts hJ hsl hc).2 x hx
    · have hk := J.kindOk_of hJ hsl
      unfold kindOk at hk
      cases hkind : (J.st s).kind <;> simp_all [isCompound, kind]
  · have hk := J.kindOk_of hJ hsl
    unfold writtenTargets at hx
    split at hx
    · rename_i ts rs hd
      have hhs : J.isHistory s = true := by
        unfold kindOk at hk
        cases hkind : (J.st s).kind <;> simp [hkind, hd, isHistory, kind] at hk ⊢
      obtain ⟨p, hp⟩ := J.hist_parent hJ hsl hhs
      have hpq : p = q ∨ J.isDescendant p q = true := by
        rcases hs' with rfl | h
        · rw [hh] at hhs
          cases hhs
        · obtain ⟨p', hp', -, hu⟩ := J.isDescendant_iff_parent.1 h
          rw [hp, Option.some.injEq] at hp'
          exact hp' ▸ hu
      have hxp : J.isDescendant x p = true := by
        have hkind : ∃ k, (J.st s).kind = .history k := by
          unfold isHistory kind at hhs
          split at hhs
          · exact ⟨_, by assumption⟩
          · cases hhs
        obtain ⟨k, hkind⟩ := hkind
        unfold kindOk at hk
        simp only [hkind, hd, show (J.st s).parent = some p from hp, Bool.and_eq_true,
          List.all_eq_true] at hk
        have := hk.2.2 x hx
        cases k with
        | shallow => exact J.isDescendant_of_parent hJ (beq_iff_eq.1 this)
        | deep => exact this
      exact (within_iff hJ hq).2 (Or.inr (hpq.elim (· ▸ hxp) (J.isDescendant_trans hxp)))
    · simp at hx

/-- A state whose subtree meets the part is in the part, or holds it. -/
theorem within_of_meets (hJ : J.WF) (hq : q < J.size) {x z : Nat} (hx : J.within q x = true)
    (hxz : J.Under x z) (hz : J.isDescendant q z = false) : J.within q z = true := by
  refine (within_iff hJ hq).2 ?_
  rcases J.under_comparable hxz ((within_iff hJ hq).1 hx) with h | h | h
  · exact h
  · exact Or.inl h.symm
  · rw [hz] at h
    cases h

/-- What `staysIn` says, with the compound state it finds. -/
theorem staysIn_iff {t : Nat} (h : J.staysIn q t = true) : (J.tr t).targets = [] ∨
    ∃ z, J.StaysBelow (J.tr t) z ∧ J.isDescendant q z = false := by
  simp only [staysIn, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h.imp_right fun ⟨z, _, h⟩ => ⟨z, h⟩

/-- The targets of a transition of the part that stays in it are in it. -/
theorem staysIn_targets (hJ : J.WF) (hq : q < J.size) {t : Nat}
    (hs : J.within q (J.tr t).source = true) (h : J.staysIn q t = true) :
    ∀ x ∈ (J.tr t).targets, J.within q x = true := by
  intro x hx
  rcases staysIn_iff h with h | ⟨z, h, hz⟩
  · simp [h] at hx
  · have hzin := within_of_meets hJ hq hs (h.2.2.elim Or.inr fun e => Or.inl e.1) hz
    have := h.2.1 x hx
    exact (within_iff hJ hq).2 (Or.inr (((within_iff hJ hq).1 hzin).elim (· ▸ this)
      (J.isDescendant_trans this)))

theorem within_moved {s : Nat} (hs : s < J.span q) : J.within q (s + q) = true := by
  simp only [within, decide_eq_true_eq]
  omega

theorem within_sub {x : Nat} (h : J.within q x = true) :
    q ≤ x ∧ x - q < J.span q ∧ x - q + q = x := by
  simp only [within, decide_eq_true_eq] at h
  omega

/-- **The part sits in the chart**, as the first states of the part's own
chart. -/
theorem cut_embeds (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false) :
    Embeds J (J.cut q fid) q (J.span q) (J.cutTr q) (J.ancestors q) := by
  have hle := J.span_le (q := q)
  have named := fun s (hs : s < J.span q) => named_within hJ hq hh (within_moved hs)
  -- The parent of a state of the part other than `q` is in it.
  have hpar : ∀ s p, s < J.span q → s ≠ 0 → J.parent (s + q) = some p → J.within q p = true := by
    intro s p hs hs0 hp
    rcases (within_iff hJ hq).1 (within_moved hs) with e | h
    · omega
    · obtain ⟨p', hp', -, hu⟩ := J.isDescendant_iff_parent.1 h
      rw [hp, Option.some.injEq] at hp'
      exact (within_iff hJ hq).2 (hp' ▸ hu)
  have hparent : ∀ s, s < J.span q → (J.cut q fid).parent s =
      if s = 0 then none else (J.parent (s + q)).map (· - q) := fun s hs => by
    simp only [parent, cut_st hs]
  have hsome : ∀ s, s < J.span q → s ≠ 0 → ∃ p, J.parent (s + q) = some p := fun s hs hs0 => by
    rcases (within_iff hJ hq).1 (within_moved hs) with e | h
    · omega
    · obtain ⟨p, hp, -⟩ := J.isDescendant_iff_parent.1 h
      exact ⟨p, hp⟩
  have hanc : ∀ s, s < J.span q →
      J.ancestors (s + q) = ((J.cut q fid).ancestors s).map (· + q) ++ J.ancestors q := by
    intro s
    induction s using Nat.strongRecOn with
    | _ s ih =>
      intro hs
      by_cases hs0 : s = 0
      · rw [(J.cut q fid).ancestors_of_not_parent (by simp [parent, hs0]), hs0]
        simp
      · obtain ⟨p, hp⟩ := hsome s hs hs0
        obtain ⟨h1, h2, h3⟩ := within_sub (hpar s p hs hs0 hp)
        have hlt := J.parent_lt hJ hp
        have hp' : (J.cut q fid).parent s = some (p - q) := by
          simp [hparent s hs, hs0, hp]
        rw [J.ancestors_of_parent hp hlt, (J.cut q fid).ancestors_of_parent hp' (by omega),
          List.map_cons, List.cons_append, ← ih (p - q) (by omega) h2, h3]
  refine
    { le := by rw [cut_size]; omega
      size := by rw [cut_size]; omega
      kind := fun s hs => by simp only [kind, cut_st hs]
      children := fun s hs => ?_, initial := fun s hs => ?_, default := fun s hs => ?_
      transitions := fun s hs => ?_
      content := fun s hs => by rw [cut_st hs]; exact ⟨rfl, rfl, rfl, rfl⟩
      parent := fun s p hs => ?_, parent_lt := fun s p hs hp => ?_
      ancestors := hanc, above := fun a ha => J.lt_of_mem_ancestors ha
      child_lt := fun s hs x hx => ?_, initial_lt := fun s hs x hx => ?_
      default_lt := fun s hs ts rs hd x hx => ?_
      tr_lt := fun t ht => (cutTr_mem (cut_tsize ▸ ht)).1
      source_lt := fun t ht => ?_, source := fun t ht => ?_
      label := fun t ht => by rw [cut_tr (cut_tsize ▸ ht)]; exact ⟨rfl, rfl, rfl⟩
      inj := fun a b ha hb e => ?_ }
  · rw [cut_st hs]
    exact (map_back fun x hx => (within_sub ((named s hs).1 x hx)).1).symm
  · rw [cut_st hs]
    exact (map_back fun x hx => (within_sub ((named s hs).2.1 x hx)).1).symm
  · rw [cut_st hs]
    cases hd : (J.st (s + q)).historyDefault with
    | none => simp
    | some d =>
      cases d with
      | parentsDefault => simp [HistoryDefault.back, HistoryDefault.moved]
      | written ts rs =>
        have := map_back fun x hx => (within_sub ((named s hs).2.2 x (by
          simpa only [writtenTargets, hd] using hx))).1
        simp only [Option.map_some, HistoryDefault.back, HistoryDefault.moved, this]
  · rw [cut_st hs, List.map_map]
    refine ((List.map_congr_left fun t ht => ?_).trans (List.map_id _)).symm
    obtain ⟨h1, h2⟩ := J.trans_facts hJ (by omega) ht
    refine (cutTr_idxOf ?_).2
    simpa [cutTable, h1, h2] using within_moved hs
  · rw [hparent s hs]
    by_cases hs0 : s = 0
    · simp only [hs0, ite_true, Nat.zero_add, reduceCtorEq, iff_false]
      intro hp
      have := J.parent_lt hJ hp
      omega
    · obtain ⟨p', hp'⟩ := hsome s hs hs0
      obtain ⟨h1, -, h3⟩ := within_sub (hpar s p' hs hs0 hp')
      simp only [hs0, ite_false, hp', Option.map_some, Option.some.injEq]
      omega
  · rw [hparent s hs] at hp
    by_cases hs0 : s = 0
    · simp [hs0] at hp
    · obtain ⟨p', hp'⟩ := hsome s hs hs0
      have := within_sub (hpar s p' hs hs0 hp')
      simp only [hs0, ite_false, hp', Option.map_some, Option.some.injEq] at hp
      omega
  · rw [cut_st hs] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (within_sub ((named s hs).1 y hy)).2.1
  · rw [cut_st hs] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (within_sub ((named s hs).2.1 y hy)).2.1
  · rw [cut_st hs] at hd
    cases hd' : (J.st (s + q)).historyDefault with
    | none => simp [hd'] at hd
    | some d =>
      cases d with
      | parentsDefault => simp [hd', HistoryDefault.back] at hd
      | written ts' rs' =>
        simp only [hd', Option.map_some, HistoryDefault.back, Option.some.injEq,
          HistoryDefault.written.injEq] at hd
        rw [← hd.1] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (within_sub ((named s hs).2.2 y (by simpa only [writtenTargets, hd'] using hy))).2.1
  · rw [cut_tr (cut_tsize ▸ ht)]
    exact (within_sub (cutTr_mem (cut_tsize ▸ ht)).2).2.1
  · rw [cut_tr (cut_tsize ▸ ht)]
    exact (within_sub (cutTr_mem (cut_tsize ▸ ht)).2).2.2.symm
  · rw [cut_tsize] at ha hb
    rcases Nat.lt_trichotomy a b with h | h | h
    · have := cutTr_lt h hb
      omega
    · exact h
    · have := cutTr_lt h ha
      omega

/-! ## The part is well formed -/

/-- A chain of defaults needs no more fuel than there are states left. -/
theorem defaultsAcyclic_fuel {c : Chart} {N : Nat}
    (hlt : ∀ h ts rs, h < N → (c.st h).historyDefault = some (.written ts rs) → ∀ x ∈ ts, x < N) :
    ∀ {F f : Nat} {seen : List Nat} {h : Nat}, (h :: seen).Nodup → (∀ x ∈ h :: seen, x < N) →
      N < f + (h :: seen).length → c.defaultsAcyclic F seen h = true →
        c.defaultsAcyclic f seen h = true
  | 0, _, _, _, _, _, _, ha => by cases ha
  | F + 1, 0, seen, h, hn, hl, hf, _ => by
    have := hn.length_le_of_subset (l₂ := List.range N) fun x hx => List.mem_range.2 (hl x hx)
    rw [List.length_range] at this
    omega
  | F + 1, f + 1, seen, h, hn, hl, hf, ha => by
    unfold defaultsAcyclic at ha ⊢
    split
    · rename_i ts rs hd
      simp only [hd, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at ha ⊢
      refine fun x hx => (ha x hx).imp_right fun h1 => ⟨h1.1, ?_⟩
      refine defaultsAcyclic_fuel hlt (List.nodup_cons.2 ⟨?_, hn⟩) (fun y hy => ?_) ?_ h1.2
      · have h2 := h1.1
        simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at h2
        simpa using h2
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hlt h ts rs (hl h (by simp)) hd y hx
        · exact hl y hy
      · simp only [List.length_cons] at hf ⊢
        omega
    · rfl

/-- Every other state of the part is below its first. -/
theorem cut_below (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false) {s : Nat}
    (hs : s < J.span q) (hs0 : s ≠ 0) : (J.cut q fid).isDescendant s 0 = true := by
  rw [← (cut_embeds (fid := fid) hJ h0 hq hh).isDescendant_eq hs, Nat.zero_add]
  exact ((within_iff hJ hq).1 (within_moved hs)).resolve_left (by omega)

theorem cut_rooted (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false) :
    (cut_embeds (fid := fid) hJ h0 hq hh).Rooted := by
  have top := fun s => cut_below (fid := fid) (s := s) hJ h0 hq hh
  intro a b ha hb hn
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · exact Or.inl (ha0.trans hb0.symm)
    · exact Or.inr (Or.inr (Or.inl (ha0 ▸ top b hb hb0)))
  · by_cases hb0 : b = 0
    · exact Or.inr (Or.inl (hb0 ▸ top a ha ha0))
    · have := List.find?_eq_none.1 hn 0 (((J.cut q fid).isDescendant_iff).1 (top a ha ha0))
      exact absurd (top b hb hb0) this

theorem targetList_one {c : Chart} {s : Nat} (hs : s < c.size) : c.targetList [s] = true := by
  simp [targetList, increasing, spec, hs]

theorem cut_mono (l : List Nat) (h : increasing l = true) (hl : ∀ t ∈ l, t ∈ J.cutTable q) :
    increasing (l.map (J.cutTable q).idxOf) = true := by
  refine increasing_of_pairwise ?_
  rw [List.pairwise_map]
  refine (increasing_pairwise h).imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨a1, a2⟩ := cutTr_idxOf (hl a ha)
  obtain ⟨b1, b2⟩ := cutTr_idxOf (hl b hb)
  rcases Nat.lt_trichotomy ((J.cutTable q).idxOf a) ((J.cutTable q).idxOf b) with h | h | h
  · exact h
  · rw [h, b2] at a2
    omega
  · have := cutTr_lt h a1
    omega

/-- **A part cut out of a well-formed chart is well formed**, when it is not
a history state and the new final state has an id of its own. -/
theorem cut_wf (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false)
    (hid : ∀ s, s < J.size → (J.st s).id ≠ fid) : (J.cut q fid).WF := by
  have E := cut_embeds (fid := fid) hJ h0 hq hh
  have hroot := cut_rooted (fid := fid) hJ h0 hq hh
  have hle := J.span_le (q := q)
  have hpos := span_pos hq
  have hsize := cut_size (J := J) (q := q) (fid := fid)
  have cases' : ∀ s, s < (J.cut q fid).size → s < J.span q ∨ s = J.span q := fun s hs => by omega
  have hids : ∀ s, s < J.span q → ((J.cut q fid).st s).id = (J.st (s + q)).id :=
    fun s hs => (E.content s hs).1.symm
  have hfin := cut_final (J := J) (q := q) (fid := fid)
  refine ⟨?_, fun s hs => ?_, fun t ht => ?_⟩
  · simp only [chartOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    refine ⟨⟨⟨⟨by omega, rfl⟩, targetList_one (by omega)⟩, ?_⟩, fun a ha b hb => ?_⟩
    · simp [parent, cut_st hpos]
    · by_cases hab : a = b
      · exact Or.inl hab
      refine Or.inr ?_
      rcases cases' a ha with h1 | rfl <;> rcases cases' b hb with h2 | rfl
      · rw [hids a h1, hids b h2]
        have := hJ.1
        simp only [chartOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
          Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at this
        exact (this.2 (a + q) (by omega) (b + q) (by omega)).resolve_left (by omega)
      · rw [hids a h1, hfin]
        exact hid _ (by omega)
      · rw [hids b h2, hfin]
        exact (hid _ (by omega)).symm
      · exact absurd rfl hab
  · rcases cases' s hs with hs | rfl
    · have hsq : s + q < J.size := by omega
      have ht := J.treeOk_of hJ hsq
      have hk := J.kindOk_of hJ hsq
      refine ⟨?_, ?_, ?_⟩
      · simp only [treeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
          beq_iff_eq] at ht ⊢
        obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := ht
        refine ⟨⟨⟨⟨?_, fun x hx => ?_⟩, ?_⟩, fun t ht => ?_⟩, ?_⟩
        · cases hp : (J.cut q fid).parent s with
          | none =>
            rw [show ((J.cut q fid).st s).parent = none from hp]
          | some p =>
            have hpJ := (E.parent s p hs).2 hp
            have hpn := E.parent_lt s p hs hp
            rw [show (J.st (s + q)).parent = some (p + q) from hpJ] at t1
            rw [show ((J.cut q fid).st s).parent = some p from hp]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
              beq_iff_eq, E.isHistory_eq hpn, E.children p hpn, Embeds.contains_moved] at t1 ⊢
            obtain ⟨⟨⟨u1, u2⟩, u3⟩, u4⟩ := t1
            refine ⟨⟨⟨by omega, u2⟩, u3⟩, ?_⟩
            rw [show s + q - 1 = s - 1 + q by omega, E.isDescendant_eq (by omega)] at u4
            exact u4.imp_left fun h => by omega
        · have hxn := E.child_lt s hs x hx
          have := t2 (x + q) (by rw [E.children s hs]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
          exact ⟨⟨by omega, by omega⟩, (E.parent x s hxn).1 this.2⟩
        · rwa [E.children s hs, Embeds.increasing_moved] at t3
        · rw [cut_st hs] at ht
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
          obtain ⟨u1, u2⟩ := t4 u hu
          have hmem : u ∈ J.cutTable q := by
            simpa [cutTable, u1, u2] using within_moved hs
          obtain ⟨v1, v2⟩ := cutTr_idxOf hmem
          refine ⟨by rw [cut_tsize]; exact v1, ?_⟩
          rw [cut_tr v1, v2]
          dsimp only
          omega
        · rw [cut_st hs]
          refine cut_mono _ t5 fun u hu => ?_
          obtain ⟨u1, u2⟩ := t4 u hu
          simpa [cutTable, u1, u2] using within_moved hs
      · refine (E.kindOk_eq hroot (by omega) hs fun hp => ⟨?_, fun hf p hpJ => ?_⟩).symm.trans hk
        · have hs0 : s = 0 := Classical.byContradiction fun hs0 => by
            obtain ⟨p, hp', -⟩ := (J.cut q fid).isDescendant_iff_parent.1
              (cut_below hJ h0 hq hh hs hs0)
            rw [hp] at hp'
            cases hp'
          rw [← E.isHistory_eq hs, hs0, Nat.zero_add, hh]
        · have hkind : (J.st (s + q)).kind = .final := by
            have := E.kind s hs
            simp only [isFinal, beq_iff_eq] at hf
            rw [← hf]
            exact this
          unfold kindOk at hk
          simp only [hkind, show (J.st (s + q)).parent = some p from hpJ, Bool.and_eq_true] at hk
          simpa using hk.2
      · have hd := (hJ.2.1 (s + q) hsq).2.2
        simp only [noDefaultCycle, Bool.or_eq_true, Bool.not_eq_true', E.isHistory_eq hs] at hd ⊢
        refine hd.imp_right fun hd => ?_
        have := E.defaultsAcyclic_eq (J.size + 1) [] s hs
        rw [List.map_nil, hd] at this
        exact defaultsAcyclic_fuel (N := J.span q) (fun h ts rs hl hd => E.default_lt h hl ts rs hd)
          (by simp) (by simpa using hs) (by simp; omega) this.symm
    · refine ⟨?_, ?_, ?_⟩
      · simp [treeOk, hfin, increasing]
      · simp [kindOk, hfin]
      · simp [noDefaultCycle, isHistory, kind, hfin]
  · have ht' : t < (J.cutTable q).length := cut_tsize ▸ ht
    obtain ⟨m1, m2⟩ := cutTr_mem ht'
    obtain ⟨s1, s2, s3⟩ := within_sub m2
    have hok := hJ.2.2 _ m1
    simp only [transitionOk, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    have hsrc := E.source_lt t ht
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have := E.transitions _ hsrc
      rw [← E.source t ht] at this
      have hmem := hok.1.2
      rw [this] at hmem
      simp only [List.contains_eq_mem, List.mem_map, decide_eq_true_eq] at hmem ⊢
      obtain ⟨u, hu, e⟩ := hmem
      have hul : u < (J.cut q fid).tsize := by
        rw [cut_st hsrc] at hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        obtain ⟨v1, v2⟩ := J.trans_facts hJ (by omega) hv
        rw [cut_tsize]
        exact (cutTr_idxOf (by simpa [cutTable, v1, v2] using within_moved hsrc)).1
      exact E.inj u t hul ht e ▸ hu
    · rw [cut_tr ht']
      dsimp only
      split
      · rename_i hin
        have hin' := staysIn_targets hJ hq m2 hin
        rw [← E.targetList_eq hroot (by omega) fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact (within_sub (hin' y hy)).2.1, map_back fun x hx => (within_sub (hin' x hx)).1]
        exact hok.2
      · exact targetList_one (by omega)

/-! ## What crosses the boundary -/

theorem inPart_eq (E : Embeds J (J.cut q fid) q (J.span q) (J.cutTr q) (J.ancestors q)) (x : Nat) :
    E.inPart x = J.within q x := by
  simp only [Embeds.inPart, within, Nat.add_comm]

/-- **A transition that `staysIn` lets pass does not cross the boundary**, be
it one of the part or not. -/
theorem cut_local (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false) {t : Nat}
    (ht : t < J.tsize) (h : J.staysIn q t = true) :
    (cut_embeds (fid := fid) hJ h0 hq hh).Local q t := by
  have E := cut_embeds (fid := fid) hJ h0 hq hh
  cases hs : J.within q (J.tr t).source
  · refine Or.inr ⟨by rw [Embeds.own, inPart_eq, hs], (staysIn_iff h).imp_right ?_⟩
    rintro ⟨z, hz, hqz⟩
    refine ⟨z, hz, fun y hy => Bool.eq_false_iff.2 fun hd => ?_⟩
    have hzin := within_of_meets hJ hq (within_moved hy) (Or.inr hd) hqz
    have hsrc : J.Under (J.tr t).source q := by
      have h1 : J.Under (J.tr t).source z := hz.2.2.elim Or.inr fun e => Or.inl e.1
      rcases (within_iff hJ hq).1 hzin with rfl | h2
      · exact h1
      · exact Or.inr (h1.elim (· ▸ h2) fun h1 => J.isDescendant_trans h1 h2)
    rw [(within_iff hJ hq).2 hsrc] at hs
    cases hs
  · obtain ⟨m1, m2⟩ := cutTr_idxOf (J := J) (q := q) (t := t) (by simp [cutTable, ht, hs])
    have hin := staysIn_targets hJ hq hs h
    refine Or.inl ⟨_, by rw [cut_tsize]; exact m1, m2.symm, ?_⟩
    have htr := cut_tr (fid := fid) m1
    rw [m2, h] at htr
    simp only [ite_true] at htr
    refine ⟨?_, by rw [m2, htr], fun x hx => ?_, ?_⟩
    · rw [m2, htr]
      exact (map_back fun x hx => (within_sub (hin x hx)).1).symm
    · rw [htr] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (within_sub (hin y hy)).2.1
    · rcases staysIn_iff h with h | ⟨z, hz, hqz⟩
      · exact Or.inl (by rw [htr]; simp [h])
      · have hzin := within_of_meets hJ hq hs (hz.2.2.elim Or.inr fun e => Or.inl e.1) hqz
        obtain ⟨-, z2, z3⟩ := within_sub hzin
        obtain ⟨-, s2, s3⟩ := within_sub hs
        refine Or.inr (Or.inl ⟨z - q, z2, ?_⟩)
        rw [htr]
        refine ⟨by rw [← E.isCompound_eq z2, z3]; exact hz.1, fun x hx => ?_, ?_⟩
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨-, y2, y3⟩ := within_sub (hin y hy)
          rw [← E.isDescendant_eq y2, y3, z3]
          exact hz.2.1 y hy
        · refine hz.2.2.imp (fun h => ?_) fun h => ⟨by dsimp only; omega, h.2⟩
          rw [← E.isDescendant_eq s2, s3, z3]
          exact h

/-! ## What the part sees -/

/-- The pair the part `q` sees of the pair `p`: the active states and the
records of the part, moved back. -/
def seen (J : Chart) (q : Nat) (p : Pair) : Pair where
  config := (p.config.filter (J.within q)).map (· - q)
  history := (p.history.filter (fun e => J.within q e.1)).map (fun e => (e.1 - q, e.2.map (· - q)))

theorem seen_get? (r : Record) (h : Nat) :
    Record.get? ((r.filter (fun e => J.within q e.1)).map (fun e => (e.1 - q, e.2.map (· - q)))) h =
      if h < J.span q then (r.get? (h + q)).map (List.map (· - q)) else none := by
  induction r with
  | nil => simp [Record.get?]
  | cons e r ih =>
    simp only [Record.get?] at ih ⊢
    rw [List.filter_cons, List.find?_cons]
    cases hw : J.within q e.1
    · simp only [Bool.false_eq_true, ite_false, ih]
      by_cases hs : h < J.span q
      · have : (e.1 == h + q) = false := by
          rw [beq_eq_false_iff_ne]
          rintro e'
          rw [e', within_moved hs] at hw
          cases hw
        simp [hs, this]
      · simp [hs]
    · obtain ⟨w1, w2, w3⟩ := within_sub hw
      simp only [ite_true, List.map_cons, List.find?_cons]
      by_cases he : e.1 = h + q
      · have h1 : e.1 - q = h := by omega
        simp [he, show h < J.span q by omega]
      · have h1 : (e.1 - q == h) = false := by simp; omega
        have h2 : (e.1 == h + q) = false := by simp [he]
        rw [h1, h2, ih]

theorem recordExits_history {c : Chart} (hc : c.WF) (cfg : List Nat) {r : Record}
    (hr : ∀ h v, r.get? h = some v → c.isHistory h = true) (order : List Nat) :
    ∀ h v, (c.recordExits cfg r order).get? h = some v → c.isHistory h = true := by
  intro h v hv
  rw [c.recordExits_get? hc] at hv
  split at hv
  · rename_i h1
    exact h1.1
  · exact hr h v hv

/-- What every pair a run reaches holds besides: the configuration is in
document order, and only history states have records. -/
theorem reaches_tidy {c : Chart} (hc : c.WF) {p : Pair} (h : c.Reaches p) :
    p.config.Pairwise (· < ·) ∧ ∀ h v, p.history.get? h = some v → c.isHistory h = true := by
  induction h with
  | first =>
    obtain ⟨-, a2, a3⟩ := c.enterStates_config { config := [], history := [] }
      (c.entrySet [] [({ source := 0, targets := c.initial }, .root)])
    refine ⟨a2 .nil, fun h v hv => ?_⟩
    rw [show c.firstEntry.pair.history = [] from a3] at hv
    cases hv
  | @micro p g ev _ _ _ ih =>
    obtain ⟨f1, -, f3⟩ := c.microstepCore_facts (Run.ofPair p) ev
      (c.select g p.config p.history ev)
    obtain ⟨-, x2, x3⟩ := c.exitStates_config (Run.ofPair p)
      (c.exitSet p.config p.history ((c.select g p.config p.history ev).map c.tr))
      (ih.1.imp Nat.ne_of_lt)
    refine ⟨f3 (x2 ih.1), ?_⟩
    rw [Run.pair, f1]
    dsimp only [Run.ofPair] at x3 ⊢
    rw [x3]
    exact recordExits_history hc _ ih.2 _

/-- **The part sees every pair of the chart**: `seen` is a pair of the part
with the same active states and records. -/
theorem cut_shadow (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false)
    {p : Pair} (hp : J.Reaches p) :
    (cut_embeds (fid := fid) hJ h0 hq hh).Shadow p (J.seen q p) := by
  have E := cut_embeds (fid := fid) hJ h0 hq hh
  obtain ⟨hs, hr⟩ := reaches_tidy hJ hp
  have hbelow := J.reaches_recordBelow hJ hp
  -- What a history state of the part holds lies below its parent.
  have held : ∀ h v, h < J.span q → p.history.get? (h + q) = some v →
      ∃ a, (J.cut q fid).parent h = some a ∧ a < J.span q ∧
        ∀ y ∈ v, J.isDescendant y (a + q) = true := by
    intro h v hl hv
    have hhist := hr _ _ hv
    rw [E.isHistory_eq hl] at hhist
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [← E.isHistory_eq hl, Nat.zero_add, hh] at hhist
      cases hhist
    obtain ⟨a, ha, -⟩ := (J.cut q fid).isDescendant_iff_parent.1 (cut_below hJ h0 hq hh hl hh0)
    refine ⟨a, ha, E.parent_lt h a hl ha, fun y hy => ?_⟩
    refine hbelow (h + q) (a + q) v ((E.parent h a hl).2 ha) ?_ y hy
    cases v with
    | nil => cases hy
    | cons y v => simp [Record.restores, hv]
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, hs, ?_, ⟨fun h hl => ?_, ?_⟩, hbelow⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (within_sub (List.mem_filter.1 hx).2).2.1
  · simp only [seen, List.mem_map, List.mem_filter]
    constructor
    · exact fun h => ⟨y + q, ⟨h, within_moved hy⟩, by omega⟩
    · rintro ⟨x, ⟨hx, hw⟩, e⟩
      have := within_sub hw
      rwa [show y + q = x by omega]
  · simp only [seen, List.pairwise_map]
    refine (hs.filter _).imp_of_mem fun {a b} ha hb hab => ?_
    have h1 := within_sub (List.mem_filter.1 ha).2
    have h2 := within_sub (List.mem_filter.1 hb).2
    omega
  · simp only [seen, seen_get?, hl, ite_true]
    cases hv : p.history.get? (h + q) with
    | none => rfl
    | some v =>
      obtain ⟨a, -, ha, hd⟩ := held h v hl hv
      simp only [Option.map_some, Option.some.injEq]
      refine (map_back fun y hy => ?_).symm
      have := J.lt_of_isDescendant (hd y hy)
      omega
  · intro h a v ha hv y hy
    simp only [seen, Record.restores, seen_get?] at hv
    by_cases hl : h < J.span q
    · simp only [hl, ite_true] at hv
      cases hg : p.history.get? (h + q) with
      | none => simp [hg] at hv
      | some w =>
        obtain ⟨a', ha', hal, hd⟩ := held h w hl hg
        rw [ha, Option.some.injEq] at ha'
        subst ha'
        have hyw : y ∈ w.map (· - q) := by
          simp only [hg, Option.map_some] at hv
          split at hv
          · rename_i e
            cases hv
            rw [Option.some.injEq] at e
            rwa [e]
          · cases hv
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hyw
        have hzd := hd z hz
        obtain ⟨u, hu, rfl⟩ := E.of_below hJ hal hzd
        rwa [Nat.add_sub_cancel, ← E.isDescendant_eq hu]
    · simp [hl] at hv

/-! ## Runs inside the part -/

/-- One microstep from the pair `p` with the event `ev`, or an eventless one,
of the transitions selected; `p` itself when the run has halted. -/
def advance (c : Chart) (p : Pair) (i : Guards × Option String) : Pair :=
  if c.halted p.config then p
  else (c.microstepCore (Run.ofPair p) i.2 (c.select i.1 p.config p.history i.2)).pair

/-- The microsteps from `p` for a list of events, each with its guards. -/
def drive (c : Chart) (p : Pair) (is : List (Guards × Option String)) : Pair :=
  is.foldl c.advance p

theorem drive_reaches {c : Chart} {p : Pair} (h : c.Reaches p)
    (is : List (Guards × Option String)) :
    c.Reaches (c.drive p is) := by
  refine foldl_inv c.Reaches h fun p i _ hp => ?_
  unfold advance
  split
  · exact hp
  · rename_i hh
    by_cases h0 : c.select i.1 p.config p.history i.2 = []
    · rw [h0, microstepCore_nil]
      exact hp
    · exact .micro i.1 i.2 hp (by simpa using hh) h0

/-- While the microsteps for `is` are taken from `p`, the chart has not
halted, and no enabled transition crosses the boundary of the part `q`. -/
def KeepsOff (J : Chart) (q : Nat) : Pair → List (Guards × Option String) → Prop
  | _, [] => True
  | p, i :: is => J.halted p.config = false ∧
      (∀ t ∈ J.enabled i.1 p.config i.2, J.staysIn q t = true) ∧ KeepsOff J q (J.advance p i) is

/-- A part that has halted takes no transition: the state it halted in is
the whole part. -/
theorem cut_halted (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false)
    (hid : ∀ s, s < J.size → (J.st s).id ≠ fid) {p p' : Pair}
    (h : (cut_embeds (fid := fid) hJ h0 hq hh).Shadow p p')
    (hhalt : (J.cut q fid).halted p'.config = true) (g : Guards) (ev : Option String) :
    (J.cut q fid).select g p'.config p'.history ev = [] := by
  have E := cut_embeds (fid := fid) hJ h0 hq hh
  have hc := cut_wf hJ h0 hq hh hid
  simp only [halted, List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hhalt
  obtain ⟨s, hs, hp, hf⟩ := hhalt
  have hsn := h.config.1 s hs
  have hs0 : s = 0 := Classical.byContradiction fun hs0 => by
    obtain ⟨p, hp', -⟩ := (J.cut q fid).isDescendant_iff_parent.1 (cut_below hJ h0 hq hh hsn hs0)
    rw [hp] at hp'
    cases hp'
  subst hs0
  have hk := (J.cut q fid).kindOk_of hc (E.lt_size hsn)
  unfold kindOk at hk
  simp only [isFinal, beq_iff_eq] at hf
  simp only [show ((J.cut q fid).st 0).kind = .final from hf, Bool.and_eq_true,
    List.isEmpty_iff] at hk
  refine List.eq_nil_iff_forall_not_mem.2 fun t ht => ?_
  have hen := (J.cut q fid).mem_removeConflicting t ht
  obtain ⟨a, ha, hfe⟩ := (J.cut q fid).mem_enabled t hen
  obtain ⟨b, -, hb⟩ := (J.cut q fid).firstEnabled_source hfe
  obtain ⟨b1, b2⟩ := (J.cut q fid).trans_facts hc (Embeds.lt_size_of_transition hb) hb
  have hbn : b < J.span q := b2 ▸ E.source_lt t b1
  by_cases hb0 : b = 0
  · rw [hb0, hk.1.1.1.1.2] at hb
    cases hb
  · obtain ⟨x, -, hx, -⟩ := (J.cut q fid).isDescendant_iff_parent.1
      (cut_below (fid := fid) hJ h0 hq hh hbn hb0)
    have h1 := (J.cut q fid).isDescendant_iff.1 (cut_below (fid := fid) hJ h0 hq hh hbn hb0)
    obtain ⟨y, hy⟩ := (J.cut q fid).exists_child_toward
      (cut_below (fid := fid) hJ h0 hq hh hbn hb0)
    have := ((J.cut q fid).parent_facts hc ((J.cut q fid).lt_size_of_parent hy.1) hy.1).2.2
    rw [hk.1.1.1.1.1] at this
    cases this

/-- **While nothing crosses the boundary, the chart and the part go
together**: from pairs that agree, the same events and guards lead to pairs
that agree. It reads both ways: a microstep of the chart is one of the part
or none, and a microstep of the part is one the chart takes. -/
theorem cut_drive (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false)
    (hid : ∀ s, s < J.size → (J.st s).id ≠ fid) :
    ∀ (is : List (Guards × Option String)) {p p' : Pair},
      (cut_embeds (fid := fid) hJ h0 hq hh).Shadow p p' → J.KeepsOff q p is →
      (cut_embeds (fid := fid) hJ h0 hq hh).Shadow (J.drive p is) ((J.cut q fid).drive p' is)
  | [], _, _, h, _ => h
  | i :: is, p, p', h, ⟨k1, k2, k3⟩ => by
    refine cut_drive hJ h0 hq hh hid is ?_ k3
    have hc := cut_wf hJ h0 hq hh hid
    have hnext := Embeds.microstep_shadow hJ hc (p := Run.ofPair p) (p' := Run.ofPair p') h
      (g := i.1) (ev := i.2) (q := q)
      fun t ht => cut_local hJ h0 hq hh (enabled_lt hJ ht) (k2 t ht)
    unfold advance
    rw [ite_eq_right (by simp [k1])]
    split
    · rename_i hhalt
      have := cut_halted hJ h0 hq hh hid h hhalt i.1 i.2
      rw [show (J.cut q fid).select i.1 (Run.ofPair p').config (Run.ofPair p').history i.2 = []
        from this, microstepCore_nil] at hnext
      exact hnext
    · exact hnext

/-- **A run of the whole chart, seen inside the part, is a run of the part
from the entry it was given**, and the other way round: from a pair the
chart reaches, while nothing crosses the boundary, a state of the part is
active in the chart exactly when the part, started from what it sees of that
pair, has it active; and the chart reaches the pair it is in. -/
theorem cut_runs (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false)
    (hid : ∀ s, s < J.size → (J.st s).id ≠ fid) {p : Pair} (hp : J.Reaches p)
    {is : List (Guards × Option String)} (hk : J.KeepsOff q p is) :
    J.Reaches (J.drive p is) ∧ ∀ s, s < J.span q →
      (s + q ∈ (J.drive p is).config ↔ s ∈ ((J.cut q fid).drive (J.seen q p) is).config) :=
  ⟨drive_reaches hp is,
    (cut_drive hJ h0 hq hh hid is (cut_shadow hJ h0 hq hh hp) hk).config.2⟩

/-- When what the part sees of the entry is its own first entry, the run it
sees is one it makes alone. -/
theorem cut_reaches (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false)
    (hid : ∀ s, s < J.size → (J.st s).id ≠ fid) {p : Pair} (hp : J.Reaches p)
    (hfirst : J.seen q p = (J.cut q fid).firstEntry.pair)
    {is : List (Guards × Option String)} (hk : J.KeepsOff q p is) :
    ∃ p', (J.cut q fid).Reaches p' ∧
      (cut_embeds (fid := fid) hJ h0 hq hh).Shadow (J.drive p is) p' :=
  ⟨_, drive_reaches (hfirst ▸ .first) is,
    cut_drive hJ h0 hq hh hid is (cut_shadow hJ h0 hq hh hp) hk⟩

/-- **An illegal configuration of the part is one of the chart**: what the
part sees of a legal configuration in which `q` is active is legal. -/
theorem cut_legal (hJ : J.WF) (h0 : 0 < q) (hq : q < J.size) (hh : J.isHistory q = false)
    {p p' : Pair} (h : (cut_embeds (fid := fid) hJ h0 hq hh).Shadow p p') (hl : J.Legal p.config)
    (hact : q ∈ p.config) : (J.cut q fid).Legal p'.config := by
  have E := cut_embeds (fid := fid) hJ h0 hq hh
  have hsz := E.le
  have up : ∀ x, x ∈ p'.config → x + q ∈ p.config := fun x hx =>
    (h.config.2 x (h.config.1 x hx)).2 hx
  refine ⟨fun x hx => ?_, fun x hx a ha => ?_, fun s hs hc => ?_, fun s hs hc x hx => ?_, ?_⟩
  · have hxn := h.config.1 x hx
    exact ⟨by omega, by rw [← E.isHistory_eq hxn]; exact (hl.states _ (up x hx)).2⟩
  · have hxn := h.config.1 x hx
    exact (h.config.2 a (E.parent_lt x a hxn ha)).1
      (hl.parent _ (up x hx) _ ((E.parent x a hxn).2 ha))
  · have hsn := h.config.1 s hs
    obtain ⟨y, hy, hya, hyu⟩ := hl.compound _ (up s hs) (by rw [E.isCompound_eq hsn]; exact hc)
    rw [E.childStates_eq hsn] at hy hyu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hlt : ∀ x ∈ (J.cut q fid).childStates s, x < J.span q := fun x hx =>
      E.child_lt s hsn x ((J.cut q fid).mem_children_of_mem_childStates hx)
    refine ⟨x, hx, (h.config.2 x (hlt x hx)).1 hya, fun z hz hza => ?_⟩
    have := hyu (z + q) (List.mem_map.2 ⟨z, hz, rfl⟩) (up z hza)
    omega
  · have hsn := h.config.1 s hs
    have hxn := E.child_lt s hsn x ((J.cut q fid).mem_children_of_mem_childStates hx)
    refine (h.config.2 x hxn).1
      (hl.parallel _ (up s hs) (by rw [E.isParallel_eq hsn]; exact hc) _ ?_)
    rw [E.childStates_eq hsn]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  · have hpos := span_pos hq
    refine ⟨0, ?_, (h.config.2 0 hpos).1 (by simpa using hact), fun y hy hya => ?_⟩
    · exact (J.cut q fid).mem_topLevel_iff.2 ⟨by omega, by simp [parent, cut_st hpos]⟩
    · refine Classical.byContradiction fun hy0 => ?_
      obtain ⟨a, ha, -⟩ := (J.cut q fid).isDescendant_iff_parent.1
        (cut_below (fid := fid) hJ h0 hq hh (h.config.1 y hya) hy0)
      rw [((J.cut q fid).mem_topLevel_iff.1 hy).2] at ha
      cases ha

end Chart
end ScxmlCore
