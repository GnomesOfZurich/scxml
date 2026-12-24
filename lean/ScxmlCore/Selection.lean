import ScxmlCore.Soundness

/-!
# What the selection returns

The transitions `Chart.select` returns, as `selectTransitions` and
`selectEventlessTransitions` with `removeConflictingTransitions` return them
(Appendix D):

- they are free of conflict: no two of them have exit sets that meet
  (`Chart.select_conflictFree`), on any chart and any configuration;
- every enabled transition that no selected transition preempts is selected
  (`Chart.select_preempted`, `Chart.select_spec`), where a transition
  preempts another when their exit sets meet and its source is a proper
  descendant of the other's, or it comes first in the enabled list and the
  other's source is not a proper descendant of its own (`Chart.Preempts`).
  This holds on a well-formed chart for a configuration in document order.

The second rests on how the enabled list is made: each atomic state of the
configuration, in document order, takes the first transition of itself and
its ancestors, nearest first. So when a transition comes before a second in
the enabled list, and a third, after both, has a source below the first's,
the second has a source below the first's too (`Chart.enabled_between`):
its atomic state lies between two states of the first source's subtree,
which is an interval (`Chart.PreOrder`), and any walk that reaches the first
source takes the first transition, so that atomic state found the second
below the first source.
-/

namespace ScxmlCore

/-! ## Lists -/

theorem mem_union {x : Nat} {a b : List Nat} : x ∈ union a b ↔ x ∈ a ∨ x ∈ b := by
  induction b generalizing a with
  | nil => simp [union]
  | cons y ys ih =>
    simp only [union, List.foldl_cons] at ih ⊢
    rw [ih, mem_ins]
    simp only [List.mem_cons]
    grind

theorem addOrd_nodup {acc : List Nat} (h : acc.Nodup) (x : Nat) : (addOrd acc x).Nodup := by
  unfold addOrd
  split
  · exact h
  · exact List.nodup_append.2 ⟨h, by simp, by grind⟩

theorem addOrd_sublist (acc : List Nat) (x : Nat) : (addOrd acc x).Sublist (acc ++ [x]) := by
  unfold addOrd
  split
  · exact List.sublist_append_left _ _
  · exact List.Sublist.refl _

/-- A list that is a sublist of a `filterMap` comes from a sublist with the
same images. -/
theorem exists_sublist_of_sublist_filterMap {f : Nat → Option Nat} :
    ∀ {L A : List Nat}, L.Sublist (A.filterMap f) →
      ∃ Y : List Nat, Y.Sublist A ∧ Y.map f = L.map some
  | L, [], h => ⟨[], List.Sublist.slnil, by simp_all⟩
  | L, a :: A, h => by
    rw [List.filterMap_cons] at h
    split at h
    · obtain ⟨Y, hY, hm⟩ := exists_sublist_of_sublist_filterMap h
      exact ⟨Y, hY.cons a, hm⟩
    · rename_i b hb
      cases h with
      | cons _ h =>
        obtain ⟨Y, hY, hm⟩ := exists_sublist_of_sublist_filterMap h
        exact ⟨Y, hY.cons a, hm⟩
      | cons_cons _ h =>
        obtain ⟨Y, hY, hm⟩ := exists_sublist_of_sublist_filterMap h
        exact ⟨a :: Y, hY.cons_cons a, by simp [hb, hm]⟩

/-- The first element of a list on which `F` gives a value: the value at
`x`, or one at an element before `x`. -/
theorem findSome?_before {F : Nat → Option Nat} {x v t : Nat} :
    ∀ {l : List Nat}, l.findSome? F = some t → x ∈ l → F x = some v →
      t = v ∨ ∃ a, [a, x].Sublist l ∧ F a = some t
  | [], _, hx, _ => by simp at hx
  | h :: l, hf, hx, hv => by
    rw [List.findSome?_cons] at hf
    by_cases hxh : x = h
    · subst hxh
      rw [hv] at hf
      exact Or.inl (Option.some.inj hf).symm
    · have hxl : x ∈ l := by simpa [hxh] using hx
      split at hf
      · rename_i w hw
        exact Or.inr ⟨h, List.cons_sublist_cons.2 (List.singleton_sublist.2 hxl),
          hw ▸ hf ▸ rfl⟩
      · rcases findSome?_before hf hxl hv with h' | ⟨a, ha, hfa⟩
        · exact Or.inl h'
        · exact Or.inr ⟨a, ha.cons h, hfa⟩

namespace Chart

variable (c : Chart)

/-! ## Exit sets -/

theorem mem_foldl_union {α : Type} {F : List Nat → α → List Nat} {Q : α → Nat → Prop}
    {x : Nat} (hF : ∀ acc t, x ∈ F acc t ↔ x ∈ acc ∨ Q t x) :
    ∀ (ts : List α) (acc : List Nat), x ∈ ts.foldl F acc ↔ x ∈ acc ∨ ∃ t ∈ ts, Q t x
  | [], _ => by simp
  | t :: ts, acc => by
    rw [List.foldl_cons, mem_foldl_union hF ts, hF]
    simp only [List.mem_cons, exists_eq_or_imp]
    grind

theorem mem_exitSet {cfg : List Nat} {r : Record} {ts : List Transition} {x : Nat} :
    x ∈ c.exitSet cfg r ts ↔ ∃ t ∈ ts, t.targets ≠ [] ∧ ∃ d, c.domain r t = some d ∧
      x ∈ cfg ∧ c.inside x d = true := by
  unfold exitSet
  rw [mem_foldl_union (Q := fun t x => t.targets ≠ [] ∧ ∃ d, c.domain r t = some d ∧
    x ∈ cfg ∧ c.inside x d = true) (fun acc t => ?_)]
  · simp
  · split
    · simp_all
    · split <;> simp_all [mem_union]

/-- The domain of a transition is the root, the source of an internal
transition, or a proper ancestor of its source. -/
theorem domain_from {r : Record} {t : Transition} {a : Nat} (h : c.domain r t = some (.state a)) :
    (a = t.source ∧ (t.type == .internal) = true) ∨ a ∈ c.ancestors t.source := by
  unfold domain at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp_all
    · simp only [findLCCA, Option.some.injEq] at h
      split at h
      · cases h
        exact Or.inr (List.mem_of_find?_eq_some ‹_›)
      · cases h

/-- The domain of a transition is the root or its source or a proper
ancestor of its source. -/
theorem domain_above {r : Record} {t : Transition} {a : Nat} (h : c.domain r t = some (.state a)) :
    a = t.source ∨ a ∈ c.ancestors t.source :=
  (c.domain_from h).imp_left And.left

/-- The exit set of one transition. -/
theorem mem_exitSet_one {cfg : List Nat} {r : Record} {t : Transition} {x : Nat} :
    x ∈ c.exitSet cfg r [t] ↔ t.targets ≠ [] ∧ ∃ d, c.domain r t = some d ∧
      x ∈ cfg ∧ c.inside x d = true := by
  simp [mem_exitSet]

theorem conflict_iff {cfg : List Nat} {r : Record} {a b : Nat} :
    c.conflict cfg r a b = true ↔
      ∃ x, x ∈ c.exitSet cfg r [c.tr a] ∧ x ∈ c.exitSet cfg r [c.tr b] := by
  simp only [conflict, List.contains_eq_mem, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩

theorem conflict_comm (cfg : List Nat) (r : Record) (a b : Nat) :
    c.conflict cfg r a b = c.conflict cfg r b a := by
  rw [Bool.eq_iff_iff, c.conflict_iff, c.conflict_iff]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩

/-- Two transitions whose sources lie above one state, each with an exit
set that is not empty, conflict: their domains lie on that state's chain
of ancestors, so one exit set holds the other. -/
theorem conflict_of_common {cfg : List Nat} {r : Record} {a b z : Nat}
    (ha : (c.tr a).source = z ∨ (c.tr a).source ∈ c.ancestors z)
    (hb : (c.tr b).source = z ∨ (c.tr b).source ∈ c.ancestors z)
    (xa : Nat) (hxa : xa ∈ c.exitSet cfg r [c.tr a])
    (xb : Nat) (hxb : xb ∈ c.exitSet cfg r [c.tr b]) : c.conflict cfg r a b = true := by
  rw [c.mem_exitSet_one] at hxa hxb
  obtain ⟨hta, da, hda, hxa, hia⟩ := hxa
  obtain ⟨htb, db, hdb, hxb, hib⟩ := hxb
  -- Each domain is the root or an ancestor of `z` or `z` itself.
  have above : ∀ {t : Transition} {d : Nat}, c.domain r t = some (.state d) →
      (t.source = z ∨ t.source ∈ c.ancestors z) → d = z ∨ d ∈ c.ancestors z := by
    intro t d hd hs
    rcases c.domain_above hd with rfl | hd <;> rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr hs
    · exact Or.inr (hs ▸ hd)
    · exact Or.inr (c.ancestors_subset hs _ hd)
  have key : ∀ {d e : Nat}, d = z ∨ d ∈ c.ancestors z → e = z ∨ e ∈ c.ancestors z →
      d = e ∨ d ∈ c.ancestors e ∨ e ∈ c.ancestors d := by
    intro d e hd he
    rcases hd with rfl | hd <;> rcases he with rfl | he
    · exact Or.inl rfl
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl hd)
    · exact c.ancestors_comparable hd he
  rw [c.conflict_iff]
  cases da with
  | root => exact ⟨xb, (c.mem_exitSet_one).2 ⟨hta, .root, hda, hxb, rfl⟩,
                    (c.mem_exitSet_one).2 ⟨htb, db, hdb, hxb, hib⟩⟩
  | state d =>
    cases db with
    | root => exact ⟨xa, (c.mem_exitSet_one).2 ⟨hta, _, hda, hxa, hia⟩,
                      (c.mem_exitSet_one).2 ⟨htb, .root, hdb, hxa, rfl⟩⟩
    | state e =>
      simp only [inside] at hia hib
      rcases key (above hda ha) (above hdb hb) with rfl | hde | hed
      · exact ⟨xa, (c.mem_exitSet_one).2 ⟨hta, _, hda, hxa, hia⟩,
          (c.mem_exitSet_one).2 ⟨htb, _, hdb, hxa, hia⟩⟩
      · exact ⟨xb, (c.mem_exitSet_one).2 ⟨hta, _, hda, hxb,
            c.isDescendant_trans hib (c.isDescendant_iff.2 hde)⟩,
          (c.mem_exitSet_one).2 ⟨htb, _, hdb, hxb, hib⟩⟩
      · exact ⟨xa, (c.mem_exitSet_one).2 ⟨hta, _, hda, hxa, hia⟩,
          (c.mem_exitSet_one).2 ⟨htb, _, hdb, hxa,
            c.isDescendant_trans hia (c.isDescendant_iff.2 hed)⟩⟩

/-! ## Conflict-free -/

theorem preempts_none {cfg : List Nat} {r : Record} {t1 : Nat} {kept : List Nat}
    (h : c.preempts cfg r t1 kept = none) : ∃ a ∈ kept, c.conflict cfg r t1 a = true ∧
      c.isDescendant (c.tr t1).source (c.tr a).source = false := by
  induction kept with
  | nil => simp [preempts] at h
  | cons t2 rest ih =>
    simp only [preempts] at h
    split at h
    · split at h
      · obtain ⟨a, ha, h⟩ := ih (Option.map_eq_none_iff.1 h)
        exact ⟨a, List.mem_cons_of_mem _ ha, h⟩
      · exact ⟨t2, List.mem_cons_self, ‹_›, Bool.eq_false_iff.2 ‹¬_›⟩
    · obtain ⟨a, ha, h⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem preempts_some {cfg : List Nat} {r : Record} {t1 : Nat} {kept gone : List Nat}
    (h : c.preempts cfg r t1 kept = some gone) :
    (∀ a ∈ kept, c.conflict cfg r t1 a = true → a ∈ gone) ∧
    (∀ a ∈ gone, c.conflict cfg r t1 a = true ∧
      c.isDescendant (c.tr t1).source (c.tr a).source = true) := by
  induction kept generalizing gone with
  | nil => simp_all [preempts]
  | cons t2 rest ih =>
    simp only [preempts] at h
    split at h
    · split at h
      · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨ih1, ih2⟩ := ih hg
        refine ⟨fun a ha hc => ?_, fun a ha => ?_⟩
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih1 a ha hc)
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact ⟨‹_›, ‹_›⟩
          · exact ih2 a ha
      · simp at h
    · obtain ⟨ih1, ih2⟩ := ih h
      refine ⟨fun a ha hc => ?_, ih2⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · simp_all
      · exact ih1 a ha hc

/-- One pass of removeConflictingTransitions for `t1`. -/
theorem removeConflicting_cons (cfg : List Nat) (r : Record) (t1 : Nat) (ts kept : List Nat) :
    (t1 :: ts).foldl (fun kept t1 =>
      match c.preempts cfg r t1 kept with
      | none => kept
      | some gone => kept.filter (fun t => !gone.contains t) ++ [t1]) kept =
    ts.foldl (fun kept t1 =>
      match c.preempts cfg r t1 kept with
      | none => kept
      | some gone => kept.filter (fun t => !gone.contains t) ++ [t1])
      (match c.preempts cfg r t1 kept with
        | none => kept
        | some gone => kept.filter (fun t => !gone.contains t) ++ [t1]) := rfl

/-- **The selection is free of conflict.** No two transitions that
removeConflictingTransitions keeps have exit sets that meet, whatever the
list it filters. -/
theorem removeConflicting_conflictFree (cfg : List Nat) (r : Record) (ts : List Nat) :
    (c.removeConflicting cfg r ts).Pairwise (fun a b => c.conflict cfg r a b = false) := by
  unfold removeConflicting
  refine foldl_inv (fun kept : List Nat => kept.Pairwise (fun a b => c.conflict cfg r a b = false))
    List.Pairwise.nil fun kept t1 _ hk => ?_
  split
  · exact hk
  · rename_i gone hg
    refine List.pairwise_append.2 ⟨hk.filter _, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb, c.conflict_comm]
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at ha
    exact Bool.eq_false_iff.2 fun hc => ha.2 ((c.preempts_some hg).1 a ha.1 hc)

/-- **The selection is free of conflict.** -/
theorem select_conflictFree (g : Guards) (cfg : List Nat) (r : Record) (ev : Option String) :
    (c.select g cfg r ev).Pairwise (fun a b => c.conflict cfg r a b = false) :=
  c.removeConflicting_conflictFree cfg r _

/-! ## The enabled list -/

theorem foldl_addOrd_sublist {f : Nat → Option Nat} {F : List Nat → Nat → List Nat}
    (hF : ∀ acc s, F acc s = (f s).elim acc (addOrd acc)) :
    ∀ (l acc : List Nat), (l.foldl F acc).Sublist (acc ++ l.filterMap f)
  | [], acc => by simp
  | s :: l, acc => by
    rw [List.foldl_cons, List.filterMap_cons, hF]
    cases f s with
    | none => exact foldl_addOrd_sublist hF l acc
    | some t =>
      exact (foldl_addOrd_sublist hF l _).trans (by
        simpa using (addOrd_sublist acc t).append (List.Sublist.refl (l.filterMap f)))

theorem foldl_addOrd_nodup {f : Nat → Option Nat} {F : List Nat → Nat → List Nat}
    (hF : ∀ acc s, F acc s = (f s).elim acc (addOrd acc)) :
    ∀ (l acc : List Nat), acc.Nodup → (l.foldl F acc).Nodup
  | [], _, h => h
  | s :: l, acc, h => by
    rw [List.foldl_cons, hF]
    cases f s with
    | none => exact foldl_addOrd_nodup hF l _ h
    | some t => exact foldl_addOrd_nodup hF l _ (addOrd_nodup h _)

theorem enabled_nodup (g : Guards) (cfg : List Nat) (ev : Option String) :
    (c.enabled g cfg ev).Nodup := by
  refine foldl_addOrd_nodup (f := c.firstEnabled g ev) (fun acc s => ?_) _ _ List.nodup_nil
  cases c.firstEnabled g ev s <;> rfl

theorem enabled_sublist (g : Guards) (cfg : List Nat) (ev : Option String) :
    (c.enabled g cfg ev).Sublist ((cfg.filter c.isAtomic).filterMap (c.firstEnabled g ev)) := by
  refine (foldl_addOrd_sublist (f := c.firstEnabled g ev) (fun acc s => ?_) _ []).trans
    (by simp)
  cases c.firstEnabled g ev s <;> rfl

/-- The state whose transitions `firstEnabled` searches first and finds one:
its source, the atomic state or one of its ancestors, finds that same
transition first among its own. -/
theorem firstEnabled_at (hwf : c.WF) {g : Guards} {ev : Option String} {s t : Nat}
    (hs : s < c.size) (h : c.firstEnabled g ev s = some t) :
    ((c.tr t).source = s ∨ (c.tr t).source ∈ c.ancestors s) ∧
      (c.st (c.tr t).source).transitions.find?
        (fun t => takes ev (c.tr t) && holds g (c.tr t)) = some t := by
  unfold firstEnabled at h
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  have hal : a < c.size := by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hs
    · exact Nat.lt_trans (c.lt_of_mem_ancestors ha) hs
  have hsrc := (c.trans_facts hwf hal (List.mem_of_find?_eq_some hf)).2
  rw [hsrc]
  exact ⟨List.mem_cons.1 ha, hf⟩

/-- Between a transition of the enabled list and a later one whose source
lies below its source, every transition has its source below too. -/
theorem enabled_between (hwf : c.WF) {g : Guards} {cfg : List Nat} {ev : Option String}
    (hsort : cfg.Pairwise (· < ·)) (hlt : ∀ x ∈ cfg, x < c.size) {k t u : Nat}
    (h : [k, t, u].Sublist (c.enabled g cfg ev))
    (hu : c.isDescendant (c.tr u).source (c.tr k).source = true) :
    c.isDescendant (c.tr t).source (c.tr k).source = true := by
  have hnd := (c.enabled_nodup g cfg ev).sublist h
  obtain ⟨Y, hY, hm⟩ :=
    exists_sublist_of_sublist_filterMap (h.trans (c.enabled_sublist g cfg ev))
  obtain ⟨y1, y2, y3, rfl⟩ : ∃ y1 y2 y3, Y = [y1, y2, y3] := by
    rcases Y with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, Y⟩⟩⟩⟩ <;> simp at hm ⊢
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hm
  obtain ⟨h1, h2, h3, -⟩ := hm
  have hYc := hY.trans (List.filter_sublist)
  have hord := hsort.sublist hYc
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    List.Pairwise.nil, and_true] at hord
  have hy : ∀ y ∈ [y1, y2, y3], y < c.size := fun y hy => hlt y (hYc.subset hy)
  obtain ⟨hk1, hfk⟩ := c.firstEnabled_at hwf (hy y1 (by simp)) h1
  obtain ⟨hu3, -⟩ := c.firstEnabled_at hwf (hy y3 (by simp)) h3
  obtain ⟨ht2, -⟩ := c.firstEnabled_at hwf (hy y2 (by simp)) h2
  obtain ⟨a, ha⟩ : ∃ a, (c.tr k).source = a := ⟨_, rfl⟩
  rw [ha] at hk1 hfk hu ⊢
  -- `y3` lies below `a`, and `y1` is `a` or below it, so `y2` lies below `a`.
  have hy3 : c.isDescendant y3 a = true := by
    rcases hu3 with hu3 | hu3
    · exact hu3 ▸ hu
    · exact c.isDescendant_trans (c.isDescendant_iff.2 hu3) hu
  have hay1 : a ≤ y1 := by
    rcases hk1 with hk1 | hk1
    · exact hk1 ▸ Nat.le_refl _
    · exact Nat.le_of_lt (c.lt_of_mem_ancestors hk1)
  have hy2 : c.isDescendant y2 a = true :=
    hwf.preOrder a y3 y2 hy3 (by omega) hord.2.1.1
  -- Searching from `y2`, `a` would find `k`; the search found `t ≠ k` first.
  have hchain : a ∈ y2 :: c.ancestors y2 := List.mem_cons_of_mem _ (c.isDescendant_iff.1 hy2)
  unfold firstEnabled at h2
  rcases findSome?_before h2 hchain hfk with rfl | ⟨b, hb, hfb⟩
  · simp at hnd
  · have hb2 := List.mem_cons.1 (hb.subset (by simp : b ∈ [b, a]))
    have hbl : b < c.size := by
      rcases hb2 with hb2 | hb2
      · exact hb2 ▸ hy y2 (by simp)
      · exact Nat.lt_trans (c.lt_of_mem_ancestors hb2) (hy y2 (by simp))
    rw [(c.trans_facts hwf hbl (List.mem_of_find?_eq_some hfb)).2]
    have hba : a < b := by
      have := (List.pairwise_cons.2 ⟨fun x hx => c.lt_of_mem_ancestors hx,
        c.ancestors_pairwise y2⟩ : (y2 :: c.ancestors y2).Pairwise (· > ·)).sublist hb
      simpa using this
    rcases hb2 with hb2 | hb2
    · exact hb2 ▸ hy2
    · rcases c.ancestors_comparable hb2 (c.isDescendant_iff.1 hy2) with rfl | h' | h'
      · omega
      · exact absurd (c.lt_of_mem_ancestors h') (by omega)
      · exact c.isDescendant_iff.2 h'

/-! ## Every transition that nothing preempts is selected -/

/-- Appendix D's preemption, over the enabled list `en`: the exit sets of
`w` and `l` meet, and the source of `w` is a proper descendant of the source
of `l`, or `w` comes before `l` in `en` and the source of `l` is not a proper
descendant of the source of `w`. -/
def Preempts (cfg : List Nat) (r : Record) (en : List Nat) (w l : Nat) : Prop :=
  c.conflict cfg r w l = true ∧
    (c.isDescendant (c.tr w).source (c.tr l).source = true ∨
      ([w, l].Sublist en ∧ c.isDescendant (c.tr l).source (c.tr w).source = false))

theorem Preempts.mono {cfg : List Nat} {r : Record} {en en' : List Nat} {w l : Nat}
    (h : c.Preempts cfg r en w l) (hs : en.Sublist en') : c.Preempts cfg r en' w l :=
  ⟨h.1, h.2.imp_right fun h => ⟨h.1.trans hs, h.2⟩⟩

/-- The invariant of removeConflictingTransitions after the prefix `P` of
the enabled list: what it keeps lies in `P`, and each transition of `P` it
does not keep is preempted by one it keeps. -/
def RCInv (cfg : List Nat) (r : Record) (P K : List Nat) : Prop :=
  (∀ k ∈ K, k ∈ P) ∧ ∀ t ∈ P, t ∉ K → ∃ w ∈ K, c.Preempts cfg r P w t

theorem rcInv_step {cfg : List Nat} {r : Record} {en P K : List Nat} {t1 : Nat}
    (hP : (P ++ [t1]).Sublist en)
    (hbetween : ∀ k t u, [k, t, u].Sublist en →
      c.isDescendant (c.tr u).source (c.tr k).source = true →
      c.isDescendant (c.tr t).source (c.tr k).source = true)
    (h : c.RCInv cfg r P K) :
    c.RCInv cfg r (P ++ [t1]) (match c.preempts cfg r t1 K with
      | none => K
      | some gone => K.filter (fun t => !gone.contains t) ++ [t1]) := by
  have hsub : P.Sublist (P ++ [t1]) := List.sublist_append_left _ _
  have before : ∀ k ∈ P, [k, t1].Sublist (P ++ [t1]) := fun k hk =>
    (List.singleton_sublist.2 hk).append (List.Sublist.refl _)
  split
  · rename_i hn
    obtain ⟨a, ha, hc, hd⟩ := c.preempts_none hn
    refine ⟨fun k hk => List.mem_append_left _ (h.1 k hk), fun t ht htK => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨w, hw, hp⟩ := h.2 t ht htK
      exact ⟨w, hw, hp.mono c hsub⟩
    · rw [List.mem_singleton.1 ht]
      exact ⟨a, ha, by rw [c.conflict_comm]; exact hc, Or.inr ⟨before a (h.1 a ha), hd⟩⟩
  · rename_i gone hg
    obtain ⟨hg1, hg2⟩ := c.preempts_some hg
    have hK' : ∀ k, k ∈ K.filter (fun t => !gone.contains t) ++ [t1] ↔
        (k ∈ K ∧ k ∉ gone) ∨ k = t1 := by
      intro k; simp
    refine ⟨fun k hk => ?_, fun t ht htK => ?_⟩
    · rcases (hK' k).1 hk with hk | rfl
      · exact List.mem_append_left _ (h.1 k hk.1)
      · simp
    · have htt1 : t ≠ t1 := fun e => htK ((hK' t).2 (Or.inr e))
      have htP : t ∈ P := by simpa [htt1] using ht
      by_cases htk : t ∈ K
      · -- `t1` removed `t`.
        have htg : t ∈ gone :=
          Classical.byContradiction fun hn => htK ((hK' t).2 (Or.inl ⟨htk, hn⟩))
        exact ⟨t1, (hK' t1).2 (Or.inr rfl), (hg2 t htg).1, Or.inl (hg2 t htg).2⟩
      · obtain ⟨w, hw, hc, hwin⟩ := h.2 t htP htk
        by_cases hwg : w ∈ gone
        · obtain ⟨hc1, hd1⟩ := hg2 w hwg
          have hmem : t1 ∈ K.filter (fun t => !gone.contains t) ++ [t1] := (hK' t1).2 (Or.inr rfl)
          rcases hwin with hd | ⟨hwt, hnd⟩
          · -- `w` was below `t`, and `t1` is below `w`: so `t1` is below `t` and
            -- their exit sets meet.
            obtain ⟨x, hx1, hx2⟩ := c.conflict_iff.1 hc
            obtain ⟨y, hy1, -⟩ := c.conflict_iff.1 hc1
            have hd' := c.isDescendant_trans hd1 hd
            exact ⟨t1, hmem, c.conflict_of_common (z := (c.tr t1).source) (Or.inl rfl)
              (Or.inr (c.isDescendant_iff.1 hd')) y hy1 x hx2, Or.inl hd'⟩
          · -- `w` came first and `t` was not below it; `t1`, after `t`, is below
            -- `w`, so `t` would be below `w` too.
            have h3 : [w, t, t1].Sublist en :=
              (hwt.append (List.Sublist.refl [t1])).trans hP
            exact absurd (hbetween w t t1 h3 hd1) (by simp [hnd])
        · exact ⟨w, (hK' w).2 (Or.inl ⟨hw, hwg⟩), Preempts.mono c ⟨hc, hwin⟩ hsub⟩

theorem rcInv_fold {cfg : List Nat} {r : Record} {en : List Nat}
    (hbetween : ∀ k t u, [k, t, u].Sublist en →
      c.isDescendant (c.tr u).source (c.tr k).source = true →
      c.isDescendant (c.tr t).source (c.tr k).source = true) :
    ∀ (rest P K : List Nat), P ++ rest = en → c.RCInv cfg r P K →
      c.RCInv cfg r en (rest.foldl (fun kept t1 =>
        match c.preempts cfg r t1 kept with
        | none => kept
        | some gone => kept.filter (fun t => !gone.contains t) ++ [t1]) K)
  | [], P, K, he, h => by simpa [← he] using h
  | t1 :: rest, P, K, he, h => by
    rw [List.foldl_cons]
    exact rcInv_fold hbetween rest (P ++ [t1]) _ (by simpa using he)
      (c.rcInv_step (by rw [← he]; simp) hbetween h)

/-- **Every enabled transition that nothing preempts is selected.** On a
well-formed chart, for a configuration in document order, each transition
the atomic states of the configuration enable is selected, or a selected
transition preempts it. -/
theorem select_preempted (hwf : c.WF) {g : Guards} {cfg : List Nat} {r : Record}
    {ev : Option String} (hsort : cfg.Pairwise (· < ·)) (hlt : ∀ x ∈ cfg, x < c.size)
    {t : Nat} (ht : t ∈ c.enabled g cfg ev) (hn : t ∉ c.select g cfg r ev) :
    ∃ w ∈ c.select g cfg r ev, c.Preempts cfg r (c.enabled g cfg ev) w t :=
  (c.rcInv_fold (fun _ _ _ h hu => c.enabled_between hwf hsort hlt h hu) _ [] []
    (by simp) ⟨by simp, by simp⟩).2 t ht hn

/-- **The selection theorem.** On a well-formed chart, for a configuration
in document order, `select` returns transitions no two of which have exit
sets that meet, and every enabled transition that no other selected
transition preempts is selected. -/
theorem select_spec (hwf : c.WF) (g : Guards) {cfg : List Nat} (r : Record)
    (ev : Option String) (hsort : cfg.Pairwise (· < ·)) (hlt : ∀ x ∈ cfg, x < c.size) :
    (c.select g cfg r ev).Pairwise (fun a b => c.conflict cfg r a b = false) ∧
    ∀ t ∈ c.enabled g cfg ev,
      (¬∃ w ∈ c.select g cfg r ev, w ≠ t ∧ c.Preempts cfg r (c.enabled g cfg ev) w t) →
      t ∈ c.select g cfg r ev := by
  refine ⟨c.select_conflictFree g cfg r ev, fun t ht hno =>
    Classical.byContradiction fun hn => ?_⟩
  obtain ⟨w, hw, hp⟩ := c.select_preempted hwf hsort hlt ht hn
  exact hno ⟨w, hw, fun e => hn (e ▸ hw), hp⟩

end Chart
end ScxmlCore
