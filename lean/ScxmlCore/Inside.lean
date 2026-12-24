import ScxmlCore.Embed

/-!
# A step seen inside a part

The microsteps of a chart `J`, seen inside a chart `c` that sits in it
(`Chart.Embeds`). `Embeds.Shadow` says that a pair of `c` is what the part
sees of a pair of `J`; `Embeds.Local` that a transition of `J` keeps to the
part or keeps away from it. `Embeds.microstep_shadow` is the step: while the
enabled transitions are local, a microstep of `J` is, seen inside the part,
the microstep `c` takes with the same event and the same guards, or nothing
when `c` selects no transition.
-/

namespace ScxmlCore

/-- Two increasing lists of the same members are equal. -/
theorem sorted_ext : ∀ {a b : List Nat}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (by simp)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).1 (by simp)) (by simp)
  | x :: a, y :: b, ha, hb, h => by
    rw [List.pairwise_cons] at ha hb
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).1 (by simp)) with e | e
      · exact e
      rcases List.mem_cons.1 ((h y).2 (by simp)) with e' | e'
      · exact e'.symm
      · have := hb.1 x e
        have := ha.1 y e'
        omega
    subst hxy
    rw [sorted_ext ha.2 hb.2 fun z => ?_]
    have hz := h z
    simp only [List.mem_cons] at hz
    constructor
    · intro hm
      rcases hz.1 (Or.inr hm) with rfl | h'
      · exact absurd (ha.1 _ hm) (Nat.lt_irrefl _)
      · exact h'
    · intro hm
      rcases hz.2 (Or.inr hm) with rfl | h'
      · exact absurd (hb.1 _ hm) (Nat.lt_irrefl _)
      · exact h'

/-- A fold over a list and a fold over the members of it a test picks, which
are the list `l'` renamed by `f`, stay related when the members picked keep
the relation on both sides and the others keep it alone. -/
theorem foldl_part {A B : Type} {R : A → B → Prop} {F : A → Nat → A} {G : B → Nat → B}
    {pick : Nat → Bool} {f : Nat → Nat} : ∀ {l l' : List Nat}, l.filter pick = l'.map f →
      (∀ a b, ∀ x ∈ l', R a b → R (F a (f x)) (G b x)) →
      (∀ a b, ∀ s ∈ l, pick s = false → R a b → R (F a s) b) →
      ∀ {a b}, R a b → R (l.foldl F a) (l'.foldl G b)
  | [], l', h, _, _, _, _, hr => by
    rw [List.filter_nil, eq_comm, List.map_eq_nil_iff] at h
    rw [h]
    exact hr
  | s :: l, l', h, hin, hout, a, b, hr => by
    cases hp : pick s
    · rw [List.filter_cons_of_neg (by simp [hp])] at h
      exact foldl_part h hin (fun a b x hx => hout a b x (by simp [hx]))
        (hout a b s (by simp) hp hr)
    · rw [List.filter_cons_of_pos hp] at h
      cases l' with
      | nil => cases h
      | cons x l' =>
        rw [List.map_cons, List.cons.injEq] at h
        rw [h.1]
        exact foldl_part h.2 (fun a b x hx => hin a b x (by simp [hx]))
          (fun a b x hx => hout a b x (by simp [hx])) (hin a b x (by simp) hr)

namespace Chart

variable {c : Chart}

/-- The states a halted configuration holds enable nothing: a top-level
final state is active alone. -/
theorem select_of_halted (hc : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg)
    (hh : c.halted cfg = true) (g : Guards) (r : Record) (ev : Option String) :
    c.select g cfg r ev = [] := by
  simp only [halted, List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
  obtain ⟨f, hf, htop, hfin⟩ := hh
  have hk : c.kind f = .final := by simpa [isFinal] using hfin
  have hat : c.isAtomic f = true := by simp [isAtomic, hk]
  have hnone : ∀ i, i ∉ c.select g cfg r ev := by
    intro i hi
    obtain ⟨s, hs, hen⟩ := c.mem_enabled i (c.mem_removeConflicting i hi)
    obtain ⟨a, ha, hai⟩ := c.firstEnabled_source hen
    have hsl := (hcfg.states s hs).1
    -- The atomic state lies below the final state, so it is that state.
    have hsf : s = f := by
      obtain ⟨t, ht, htl, hu⟩ := c.exists_top hc s hsl
      have htc := hcfg.under hs hu
      have : t = f := by
        obtain ⟨w, -, -, hw⟩ := hcfg.root
        rw [hw t (c.mem_topLevel_iff.2 ⟨htl, ht⟩) htc,
          hw f (c.mem_topLevel_iff.2 ⟨(hcfg.states f hf).1, htop⟩) hf]
      subst this
      rcases hu with rfl | hu
      · rfl
      · rw [c.not_desc_of_atomic hc hat] at hu
        cases hu
    subst hsf
    have hkind := c.kindOk_of hc hsl
    have hanc : c.ancestors s = [] := c.ancestors_of_not_parent (by simp [htop])
    rw [hanc, List.mem_singleton] at ha
    subst ha
    unfold kindOk at hkind
    simp only [show (c.st a).kind = .final from hk, Bool.and_eq_true, List.isEmpty_iff] at hkind
    rw [hkind.1.1.1.1.2] at hai
    cases hai
  exact List.eq_nil_iff_forall_not_mem.2 hnone

theorem ancestorsWithin_inside {s a : Nat} {stop d : Dom} (h : a ∈ c.ancestorsWithin s stop d) :
    c.inside a d = true := by
  have : ∀ l : List Nat, a ∈ l.takeWhile (fun a => c.inside a d) → c.inside a d = true := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons b l ih =>
      rw [List.takeWhile_cons]
      split
      · rename_i hb
        intro h
        rcases List.mem_cons.1 h with rfl | h
        · exact hb
        · exact ih h
      · intro h; cases h
  exact this _ h

/-- Nothing above a state outside a domain is entered below that domain. -/
theorem ancestorsWithin_outside {s : Nat} {stop d : Dom} (h : c.inside s d = false) :
    c.ancestorsWithin s stop d = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
  have h1 := c.mem_ancestors_of_mem_ancestorsWithin ha
  rw [c.inside_trans (c.isDescendant_iff.2 h1) (c.ancestorsWithin_inside ha)] at h
  cases h

namespace Embeds

variable {J : Chart} {k n : Nat} {τ : Nat → Nat} {above : List Nat}

/-- What the part sees of a list, picked by a test that holds in the part
alone. -/
theorem View.filter {P : Embeds J c k n τ above} {l l' : List Nat} (h : P.View l l')
    (hs : l.Pairwise (· < ·)) (hs' : l'.Pairwise (· < ·)) {f f' : Nat → Bool}
    (hin : ∀ x, f x = true → ∃ y, y < n ∧ x = y + k) (heq : ∀ y, y < n → f (y + k) = f' y) :
    l.filter f = (l'.filter f').map (· + k) := by
  refine sorted_ext (hs.filter _) ?_ fun x => ?_
  · rw [List.pairwise_map]
    exact (hs'.filter _).imp fun h => by omega
  · simp only [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨hx, hf⟩
      obtain ⟨y, hy, rfl⟩ := hin x hf
      exact ⟨y, ⟨(h.2 y hy).1 hx, by rwa [← heq y hy]⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hf⟩, rfl⟩
      exact ⟨(h.2 y (h.1 y hy)).2 hy, by rwa [heq y (h.1 y hy)]⟩

/-- Whether the position `x` of `J` is a state of the part. -/
def inPart (_ : Embeds J c k n τ above) (x : Nat) : Bool := decide (k ≤ x ∧ x < n + k)

theorem inPart_iff (P : Embeds J c k n τ above) {x : Nat} :
    P.inPart x = true ↔ ∃ y, y < n ∧ x = y + k := by
  simp only [inPart, decide_eq_true_eq]
  exact ⟨fun h => ⟨x - k, by omega, by omega⟩, fun ⟨y, h1, h2⟩ => by omega⟩

/-- Whether the transition `t` of `J` has its source in the part. -/
def own (P : Embeds J c k n τ above) (t : Nat) : Bool := P.inPart (J.tr t).source

theorem own_tr (P : Embeds J c k n τ above) {t : Nat} (ht : t < c.tsize) : P.own (τ t) = true :=
  P.inPart_iff.2 ⟨_, P.source_lt t ht, P.source t ht⟩

/-- The pair `p'` of `c` is what the part sees of the pair `p` of `J`: its
configuration holds the active states of the part, and its record what `p`
records for the history states of the part. -/
structure Shadow (P : Embeds J c k n τ above) (p p' : Pair) : Prop where
  config : P.View p.config p'.config
  sorted : p.config.Pairwise (· < ·)
  sorted' : p'.config.Pairwise (· < ·)
  record : P.Holds p.history p'.history
  below : J.RecordBelow p.history

/-- The transition `t` of `J` keeps away from the part: it has no target, or
it stays below a compound state that holds no state of the part. -/
def Away (_ : Embeds J c k n τ above) (t : Nat) : Prop :=
  (J.tr t).targets = [] ∨
    ∃ z, J.StaysBelow (J.tr t) z ∧ ∀ y, y < n → J.isDescendant (y + k) z = false

/-- The transition `t` of `J` does not cross the boundary of the part: it is
one of the part that keeps to it, or one from outside that keeps away. -/
def Local (P : Embeds J c k n τ above) (q t : Nat) : Prop :=
  (∃ t', t' < c.tsize ∧ t = τ t' ∧ P.Keeps q t') ∨ (P.own t = false ∧ P.Away t)

/-! ## The selection -/

theorem firstEnabled_eq (hc : c.WF) (P : Embeds J c k n τ above) (g : Guards) (ev : Option String)
    {s : Nat} (hs : s < n) : J.firstEnabled g ev (s + k) =
      ((c.firstEnabled g ev s).map τ).or (above.findSome? (fun a =>
        (J.st a).transitions.find? (fun t => takes ev (J.tr t) && holds g (J.tr t)))) := by
  have one : ∀ a, a < n → (J.st (a + k)).transitions.find? (fun t =>
      takes ev (J.tr t) && holds g (J.tr t)) =
      ((c.st a).transitions.find? (fun t => takes ev (c.tr t) && holds g (c.tr t))).map τ := by
    intro a ha
    rw [P.transitions a ha, List.find?_map]
    have : ∀ l : List Nat, (∀ t ∈ l, t < c.tsize) →
        l.find? ((fun t => takes ev (J.tr t) && holds g (J.tr t)) ∘ τ) =
          l.find? (fun t => takes ev (c.tr t) && holds g (c.tr t)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons t l ih =>
        obtain ⟨h1, h2⟩ := P.label t (hl t (by simp))
        rw [List.find?_cons, List.find?_cons, ih fun u hu => hl u (by simp [hu])]
        simp only [Function.comp, takes, holds, h1, h2]
    rw [this _ fun t ht => (c.trans_facts hc (P.lt_size ha) ht).1]
  have all : ∀ l : List Nat, (∀ a ∈ l, a < n) → (l.map (· + k)).findSome? (fun a =>
      (J.st a).transitions.find? (fun t => takes ev (J.tr t) && holds g (J.tr t))) =
      (l.findSome? (fun a => (c.st a).transitions.find? (fun t =>
        takes ev (c.tr t) && holds g (c.tr t)))).map τ := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, one a (hl a (by simp)),
        ih fun b hb => hl b (by simp [hb])]
      cases (c.st a).transitions.find? (fun t => takes ev (c.tr t) && holds g (c.tr t)) <;>
        rfl
  have hl : ∀ a ∈ s :: c.ancestors s, a < n := fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hs
    · exact Nat.lt_trans (c.lt_of_mem_ancestors ha) hs
  unfold firstEnabled
  rw [P.ancestors s hs, ← List.cons_append, ← List.map_cons (f := (· + k)), List.findSome?_append,
    all _ hl]

/-- A list of transitions of `J`, picked by source, is a list of `c`. -/
def Trans (P : Embeds J c k n τ above) (l l' : List Nat) : Prop :=
  l.filter P.own = l'.map τ ∧ ∀ t ∈ l', t < c.tsize

theorem Trans.mem {P : Embeds J c k n τ above} {l l' : List Nat} (h : P.Trans l l') {t : Nat}
    (ht : t < c.tsize) : τ t ∈ l ↔ t ∈ l' := by
  have : τ t ∈ l.filter P.own ↔ τ t ∈ l := by simp [List.mem_filter, P.own_tr ht]
  rw [← this, h.1, List.mem_map]
  exact ⟨fun ⟨u, hu, e⟩ => P.inj u t (h.2 u hu) ht e ▸ hu, fun h => ⟨t, h, rfl⟩⟩

theorem lt_size_of_transition {c : Chart} {a t : Nat} (h : t ∈ (c.st a).transitions) :
    a < c.size := by
  refine Classical.byContradiction fun ha => ?_
  have : ¬a < c.states.size := ha
  simp only [st, Array.getD, this, dite_false] at h
  cases h

/-- **The transitions the part enables are those `c` enables.** -/
theorem enabled_eq (hJ : J.WF) (hc : c.WF) (P : Embeds J c k n τ above) {cfg cfg' : List Nat}
    (h : P.View cfg cfg') (hs : cfg.Pairwise (· < ·)) (hs' : cfg'.Pairwise (· < ·)) (g : Guards)
    (ev : Option String) : P.Trans (J.enabled g cfg ev) (c.enabled g cfg' ev) := by
  have hl : (cfg.filter J.isAtomic).filter P.inPart = (cfg'.filter c.isAtomic).map (· + k) := by
    rw [List.filter_filter]
    refine h.filter hs hs' (fun x hx => P.inPart_iff.1 (Bool.and_eq_true_iff.1 hx).1)
      fun y hy => ?_
    rw [P.isAtomic_eq hy, P.inPart_iff.2 ⟨y, hy, rfl⟩, Bool.true_and]
  -- A transition of a state above the part, or outside it, is not of the part.
  have outside : ∀ a t, P.inPart a = false → t ∈ (J.st a).transitions →
      P.own t = false := fun a t ha ht => by
    rw [own, (J.trans_facts hJ (lt_size_of_transition ht) ht).2, ha]
  have skip : ∀ (acc acc' : List Nat) t, P.own t = false → P.Trans acc acc' →
      P.Trans (addOrd acc t) acc' := fun acc acc' t ht h => by
    refine ⟨?_, h.2⟩
    unfold addOrd
    split
    · exact h.1
    · rw [List.filter_append, h.1]
      simp [ht]
  refine foldl_part hl (fun acc acc' s hsm hacc => ?_) (fun acc acc' s hsm hso hacc => ?_)
    ⟨rfl, by simp⟩
  · have hsn := h.1 s (List.mem_filter.1 hsm).1
    rw [P.firstEnabled_eq hc g ev hsn]
    cases hf : c.firstEnabled g ev s with
    | some t =>
      obtain ⟨a, ha, hat⟩ := c.firstEnabled_source hf
      have han : a < n := by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hsn
        · exact Nat.lt_trans (c.lt_of_mem_ancestors ha) hsn
      have htl := (c.trans_facts hc (P.lt_size han) hat).1
      simp only [Option.map_some, Option.some_or]
      have hm := hacc.mem htl
      unfold addOrd
      simp only [List.contains_eq_mem, hm]
      split
      · exact hacc
      · refine ⟨by simp [List.filter_append, hacc.1, P.own_tr htl], fun u hu => ?_⟩
        rcases List.mem_append.1 hu with hu | hu
        · exact hacc.2 u hu
        · rw [List.mem_singleton.1 hu]
          exact htl
    | none =>
      simp only [Option.map_none, Option.none_or]
      split
      · rename_i t ht
        obtain ⟨a, ha, hat⟩ := List.exists_of_findSome?_eq_some ht
        have hak := P.above a ha
        exact skip _ _ _ (outside a t (by simp [inPart]; omega)
          (List.mem_of_find?_eq_some hat)) hacc
      · exact hacc
  · split
    · rename_i t ht
      obtain ⟨a, ha, hat⟩ := J.firstEnabled_source ht
      refine skip _ _ _ (outside a t (Bool.eq_false_iff.2 fun hh => ?_) hat) hacc
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hh] at hso
        cases hso
      · obtain ⟨y, hy, rfl⟩ := P.inPart_iff.1 hh
        rw [P.inPart_iff.2 (P.of_below hJ hy (J.isDescendant_iff.2 ha))] at hso
        cases hso
    · exact hacc

theorem exitSet_keeps (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} {p p' : Pair}
    (h : P.Shadow p p') {q t : Nat} (ht : t < c.tsize) (hk : P.Keeps q t) (x : Nat) :
    x ∈ J.exitSet p.config p.history [J.tr (τ t)] ↔
      ∃ y, y < n ∧ x = y + k ∧ y ∈ c.exitSet p'.config p'.history [c.tr t] := by
  obtain ⟨hd, hfit⟩ := P.domain_eq hc h.record ht hk
  have hne : (J.tr (τ t)).targets ≠ [] ↔ (c.tr t).targets ≠ [] := by simp [hk.targets]
  simp only [mem_exitSet_one, hd, Option.map_eq_some_iff, hne]
  constructor
  · rintro ⟨h0, _, ⟨d, hdd, rfl⟩, hx, hi⟩
    obtain ⟨y, hy, rfl⟩ := P.of_inside_dom hJ (hfit d hdd) hi
    exact ⟨y, hy, rfl, h0, d, hdd, (h.config.2 y hy).1 hx, by
      rwa [P.inside_dom (hfit d hdd) hy] at hi⟩
  · rintro ⟨y, hy, rfl, h0, d, hdd, hx, hi⟩
    exact ⟨h0, _, ⟨d, hdd, rfl⟩, (h.config.2 y hy).2 hx, by rwa [P.inside_dom (hfit d hdd) hy]⟩

theorem exitSet_away (hJ : J.WF) {P : Embeds J c k n τ above} {p p' : Pair} (h : P.Shadow p p')
    {t : Nat} (ha : P.Away t) {y : Nat} (hy : y < n) :
    y + k ∉ J.exitSet p.config p.history [J.tr t] := by
  rw [mem_exitSet_one]
  rintro ⟨h0, d, hd, -, hi⟩
  rcases ha with ha | ⟨z, hz, hout⟩
  · exact h0 ha
  · obtain ⟨a, rfl, hu⟩ := hz.domain hJ h.below hd
    have := J.desc_of_desc_under hi hu
    rw [hout y hy] at this
    cases this

theorem conflict_keeps (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} {p p' : Pair}
    (h : P.Shadow p p') {q a b : Nat} (ha : a < c.tsize) (hb : b < c.tsize) (hka : P.Keeps q a)
    (hkb : P.Keeps q b) : J.conflict p.config p.history (τ a) (τ b) =
      c.conflict p'.config p'.history a b := by
  rw [Bool.eq_iff_iff, conflict_iff, conflict_iff]
  simp only [exitSet_keeps hJ hc h ha hka, exitSet_keeps hJ hc h hb hkb]
  constructor
  · rintro ⟨x, ⟨y, _, rfl, h1⟩, ⟨z, _, e, h2⟩⟩
    obtain rfl : y = z := by omega
    exact ⟨y, h1, h2⟩
  · rintro ⟨y, h1, h2⟩
    have hy := h.config.1 y ((c.mem_exitSet_one).1 h1).2.choose_spec.2.1
    exact ⟨_, ⟨y, hy, rfl, h1⟩, ⟨y, hy, rfl, h2⟩⟩

theorem conflict_away (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} {p p' : Pair}
    (h : P.Shadow p p') {q a b : Nat} (ha : a < c.tsize) (hka : P.Keeps q a) (hb : P.Away b) :
    J.conflict p.config p.history (τ a) b = false := by
  refine Bool.eq_false_iff.2 fun hh => ?_
  obtain ⟨x, h1, h2⟩ := J.conflict_iff.1 hh
  obtain ⟨y, hy, rfl, -⟩ := (exitSet_keeps hJ hc h ha hka x).1 h1
  exact exitSet_away hJ h hb hy h2

/-- **The transitions `J` selects in the part are those `c` selects**, while
those it enables do not cross the boundary. -/
theorem select_eq (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} {p p' : Pair}
    (h : P.Shadow p p') {q : Nat} {g : Guards} {ev : Option String}
    (hl : ∀ t ∈ J.enabled g p.config ev, P.Local q t) :
    P.Trans (J.select g p.config p.history ev) (c.select g p'.config p'.history ev) := by
  have hen := P.enabled_eq hJ hc h.config h.sorted h.sorted' g ev
  have keeps : ∀ t, t < c.tsize → P.Local q (τ t) → P.Keeps q t := by
    rintro t ht (⟨u, hu, e, hk⟩ | ⟨h, -⟩)
    · rwa [P.inj t u ht hu e]
    · rw [P.own_tr ht] at h
      cases h
  have away : ∀ t, P.own t = false → P.Local q t → P.Away t := by
    rintro t ht (⟨u, hu, rfl, -⟩ | ⟨-, h⟩)
    · rw [P.own_tr hu] at ht
      cases ht
    · exact h
  let R : List Nat → List Nat → Prop := fun kept kept' =>
    P.Trans kept kept' ∧ ∀ t ∈ kept, P.Local q t
  suffices R (J.select g p.config p.history ev) (c.select g p'.config p'.history ev) from this.1
  refine foldl_part hen.1 (fun kept kept' t ht hr => ?_) (fun kept kept' t ht hto hr => ?_)
    ⟨⟨rfl, by simp⟩, by simp⟩
  · -- A transition of the part meets the same conflicts on both sides.
    have htl := hen.2 t ht
    have hloc := hl _ ((hen.mem htl).2 ht)
    have hk := keeps t htl hloc
    have pre : ∀ kept kept' : List Nat, R kept kept' →
        J.preempts p.config p.history (τ t) kept =
          (c.preempts p'.config p'.history t kept').map (List.map τ) := by
      intro kept
      induction kept with
      | nil =>
        intro kept' hr
        have := hr.1.1
        rw [List.filter_nil, eq_comm, List.map_eq_nil_iff] at this
        rw [this]
        rfl
      | cons a kept ih =>
        intro kept' ⟨⟨h1, h2⟩, h3⟩
        cases ho : P.own a
        · rw [List.filter_cons_of_neg (by simp [ho])] at h1
          rw [preempts, conflict_away hJ hc h htl hk (away a ho (h3 a (by simp)))]
          exact ih kept' ⟨⟨h1, h2⟩, fun u hu => h3 u (by simp [hu])⟩
        · rw [List.filter_cons_of_pos ho] at h1
          cases kept' with
          | nil => cases h1
          | cons b kept' =>
            rw [List.map_cons, List.cons.injEq] at h1
            have hbl := h2 b (by simp)
            obtain ⟨rfl, h1⟩ := h1
            have := ih kept' ⟨⟨h1, fun u hu => h2 u (by simp [hu])⟩,
              fun u hu => h3 u (by simp [hu])⟩
            rw [preempts, preempts, this,
              conflict_keeps hJ hc h htl hbl hk (keeps b hbl (h3 _ (by simp))),
              P.source t htl, P.source b hbl, P.isDescendant_eq (P.source_lt t htl)]
            split
            · split
              · cases c.preempts p'.config p'.history t kept' <;> rfl
              · rfl
            · rfl
    rw [pre kept kept' hr]
    cases hp : c.preempts p'.config p'.history t kept' with
    | none => exact hr
    | some gone =>
      have hgone : ∀ u ∈ gone, u ∈ kept' := by
        have : ∀ (kept' gone : List Nat), c.preempts p'.config p'.history t kept' = some gone →
            ∀ u ∈ gone, u ∈ kept' := by
          intro kept'
          induction kept' with
          | nil => intro gone hp; cases hp; simp
          | cons a kept' ih =>
            intro gone hp u hu
            rw [preempts] at hp
            split at hp
            · split at hp
              · obtain ⟨gone', h', rfl⟩ := Option.map_eq_some_iff.1 hp
                rcases List.mem_cons.1 hu with rfl | hu
                · simp
                · simp [ih gone' h' u hu]
              · cases hp
            · simp [ih gone hp u hu]
        exact this kept' gone hp
      simp only [Option.map_some]
      refine ⟨⟨?_, fun u hu => ?_⟩, fun u hu => ?_⟩
      · rw [List.filter_append, List.map_append, List.filter_filter]
        have e1 : [τ t].filter P.own = [t].map τ := by simp [P.own_tr htl]
        rw [e1]
        congr 1
        have : (fun a => P.own a && !(gone.map τ).contains a) =
            fun a => !(gone.map τ).contains a && P.own a := funext fun a => Bool.and_comm _ _
        rw [this, ← List.filter_filter, hr.1.1, List.filter_map]
        congr 1
        refine List.filter_congr fun u hu => ?_
        simp only [Function.comp]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
        exact ⟨fun ⟨v, hv, e⟩ => P.inj v u (hr.1.2 v (hgone v hv)) (hr.1.2 u hu) e ▸ hv,
          fun h => ⟨u, h, rfl⟩⟩
      · rcases List.mem_append.1 hu with hu | hu
        · exact hr.1.2 u (List.mem_filter.1 hu).1
        · rw [List.mem_singleton.1 hu]
          exact htl
      · rcases List.mem_append.1 hu with hu | hu
        · exact hr.2 u (List.mem_filter.1 hu).1
        · rw [List.mem_singleton.1 hu]
          exact hloc
  · -- A transition from outside takes none of the part's away.
    have hloc := hl t ht
    have hta := away t hto hloc
    split
    · exact hr
    · rename_i gone hp
      refine ⟨⟨?_, hr.1.2⟩, fun u hu => ?_⟩
      · rw [List.filter_append, List.filter_filter]
        have e1 : [t].filter P.own = [] := by simp [hto]
        rw [e1, List.append_nil, ← hr.1.1]
        refine List.filter_congr fun u hu => ?_
        cases ho : P.own u
        · rfl
        · rw [Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff]
          intro hg
          have hcf := ((J.preempts_some hp).2 u (by simpa using hg)).1
          rcases hr.2 u hu with ⟨v, hv, rfl, hk⟩ | ⟨h', -⟩
          · rw [conflict_comm, conflict_away hJ hc h hv hk hta] at hcf
            cases hcf
          · rw [ho] at h'
            cases h'
      · rcases List.mem_append.1 hu with hu | hu
        · exact hr.2 u (List.mem_filter.1 hu).1
        · rw [List.mem_singleton.1 hu]
          exact hloc

/-! ## The microstep -/

/-- What each transition of a microstep enters, as a step of the fold that
`entrySet` makes. -/
def enterOne (c : Chart) (r r1 : Record) (e : Entering) (t : Transition) : Entering :=
  match (if t.targets.isEmpty then none else (c.domain r t).map (t, ·)) with
  | some (t, d) =>
    (c.effTargets r1 t.targets).foldl (fun e s => c.addAnc r1 d c.entryFuel s d e)
      ((c.effTargets r1 t.targets).foldl (fun e s => c.addDesc r1 d c.entryFuel s e)
        { e with historyContent := union e.historyContent (c.effDefaults r1 t.targets) })
  | none => e

theorem entrySet_eq (c : Chart) (r r1 : Record) (ts : List Nat) :
    c.entrySet r1 ((ts.map c.tr).filterMap (fun t =>
      if t.targets.isEmpty then none else (c.domain r t).map (t, ·))) =
      ts.foldl (fun e t => enterOne c r r1 e (c.tr t)) {} := by
  unfold entrySet
  rw [List.foldl_filterMap, List.foldl_map]
  congr 1
  funext e t
  unfold enterOne
  cases (if (c.tr t).targets.isEmpty then none else
    (c.domain r (c.tr t)).map ((c.tr t), ·)) <;> rfl

theorem entryFuel_big (c : Chart) : 2 * c.size + 1 < c.entryFuel := by
  have : c.size + 1 ≤ (c.size + 1) * (c.size + 1) := Nat.le_mul_of_pos_left _ (by omega)
  unfold entryFuel
  rw [Nat.mul_assoc]
  omega

theorem entryFuel_le (P : Embeds J c k n τ above) : c.entryFuel ≤ J.entryFuel := by
  have hs := P.size
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)

theorem enterOne_keeps (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} {r r' r1 r1' : Record}
    (hr : P.Holds r r') (hr1 : P.Holds r1 r1') {q t : Nat} (ht : t < c.tsize) (hk : P.Keeps q t)
    {e e' : Entering} (he : P.Sees e e') :
    P.Sees (enterOne J r r1 e (J.tr (τ t))) (enterOne c r' r1' e' (c.tr t)) := by
  obtain ⟨hd, hfit⟩ := P.domain_eq hc hr ht hk
  simp only [enterOne, hd, hk.targets, List.isEmpty_map]
  by_cases h0 : (c.tr t).targets.isEmpty = true
  · simpa [h0] using he
  cases hdc : c.domain r' (c.tr t) with
  | none => simpa [h0, hdc] using he
  | some d =>
    have hf := hfit d hdc
    obtain ⟨h1, h2⟩ := P.effTargets_eq hc hr1 hk.lt
    have hlt := P.effTargets_lt hc hr1.below hk.lt
    have hD : ∀ x, x < n → J.inside (x + k) (dom k q d) = c.inside x d :=
      fun x hx => P.inside_dom hf hx
    have big := entryFuel_big c
    obtain ⟨kD, kA⟩ := P.entry_sees hJ hc hr1 hD c.entryFuel J.entryFuel P.entryFuel_le
    simp only [h0, Bool.false_eq_true, ite_false, Option.map_some, hk.targets, h1, h2]
    refine P.fold_sees (fun e e' x hx he => kA x d _ e e' (hlt x hx) ?_ (by omega)
      (fun _ _ _ _ => by omega) he) (P.fold_sees (fun e e' x hx he =>
        kD x e e' (hlt x hx) (by omega) he)
        ⟨he.states, he.defaultEntry, he.historyContent.union
          fun y hy => ?_⟩)
    · cases hin : c.inside x d
      · rw [ancestorsWithin_outside hin, ancestorsWithin_outside ((hD x (hlt x hx)).trans hin)]
        rfl
      · exact P.ancestorsWithin_eq (hlt x hx) hf hin hD
    · -- A default the targets take is a history state of the part.
      exact P.effDefaults_lt hc hk.lt y hy

theorem enterOne_away (hJ : J.WF) {P : Embeds J c k n τ above} {r r1 : Record}
    (hr : J.RecordBelow r) (hr1 : J.RecordBelow r1) {t : Nat} (ha : P.Away t) {e e' : Entering}
    (he : P.Sees e e') : P.Sees (enterOne J r r1 e (J.tr t)) e' := by
  unfold enterOne
  by_cases h0 : (J.tr t).targets.isEmpty = true
  · simpa [h0] using he
  rcases ha with ha | ⟨z, hz, hout⟩
  · simp [ha] at h0
  cases hd : J.domain r (J.tr t) with
  | none => simpa [h0, hd] using he
  | some d =>
    obtain ⟨a, rfl, hu⟩ := hz.domain hJ hr hd
    have below := effTargets_below hJ hr1 hz.2.1
    have hZ : ∀ x y, J.isDescendant x y = true → J.isDescendant y z = true →
        J.isDescendant x z = true := fun x y h1 h2 => J.isDescendant_trans h1 h2
    obtain ⟨kD, kA⟩ := entry_adds hJ hr1 (Z := fun x => J.isDescendant x z = true) hZ (.state a)
      J.entryFuel
    simp only [h0, Bool.false_eq_true, ite_false, Option.map_some]
    have start : Adds (fun x => J.isDescendant x z = true) e
        { e with historyContent := union e.historyContent (J.effDefaults r1 (J.tr t).targets) } :=
      fun x hx => ⟨Iff.rfl, Iff.rfl, by
        rw [mem_union]
        exact or_iff_left fun h => hx (effDefaultsAux_below hJ r1 J.histFuel [] _ hz.2.1 x h)⟩
    refine he.adds (start.trans (Adds.trans (fold_adds (fun e x hx =>
      kD x e (J.lt_size_of_isDescendant (below x hx)) (below x hx)) _)
        (fold_adds (fun e x hx => kA x (.state a) e fun b hb =>
          J.desc_of_desc_under (ancestorsWithin_inside hb) hu) _))) fun y hy h => ?_
    rw [hout y hy] at h
    cases h

/-- What a history state of the part records is what `c` records. -/
theorem recordOf_eq (hJ : J.WF) {P : Embeds J c k n τ above} {p p' : Pair} (h : P.Shadow p p')
    {a x : Nat} (ha : a < n) (hx : x < n) :
    J.recordOf p.config (a + k) (x + k) = (c.recordOf p'.config a x).map (· + k) := by
  simp only [recordOf, P.kind x hx]
  split
  · refine h.config.filter h.sorted h.sorted' (fun y hy => ?_) fun y hy => ?_
    · exact P.of_below hJ ha (Bool.and_eq_true_iff.1 hy).2
    · rw [P.isAtomic_eq hy, P.isDescendant_eq hy]
  · refine h.config.filter h.sorted h.sorted' (fun y hy => ?_) fun y hy => ?_
    · exact P.of_below hJ ha (J.isDescendant_of_parent hJ (beq_iff_eq.1 hy))
    · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, P.parent y _ hy]

/-- What a microstep of `J` exits and enters inside the part is what the
microstep of `c` exits and enters, and so is what the exits leave. -/
theorem microstep_facts (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} {p p' : Run}
    (h : P.Shadow p.pair p'.pair) {q : Nat} {g : Guards} {ev : Option String}
    (hl : ∀ t ∈ J.enabled g p.config ev, P.Local q t) :
    let ts := J.select g p.config p.history ev
    let ts' := c.select g p'.config p'.history ev
    let exit := J.exitSet p.config p.history (ts.map J.tr)
    let exit' := c.exitSet p'.config p'.history (ts'.map c.tr)
    let left := J.exitStates p exit
    let left' := c.exitStates p' exit'
    (∀ y, y < n → (y + k ∈ exit ↔ y ∈ exit')) ∧
    P.Sees
      (J.entrySet left.history ((ts.map J.tr).filterMap (fun t =>
        if t.targets.isEmpty then none else (J.domain p.history t).map (t, ·))))
      (c.entrySet left'.history ((ts'.map c.tr).filterMap (fun t =>
        if t.targets.isEmpty then none else (c.domain p'.history t).map (t, ·)))) ∧
    P.Shadow left.pair left'.pair := by
  dsimp only
  have hsel : P.Trans (J.select g p.config p.history ev) (c.select g p'.config p'.history ev) :=
    select_eq hJ hc h hl
  have hloc : ∀ t ∈ J.select g p.config p.history ev, P.Local q t :=
    fun t ht => hl t (J.mem_removeConflicting t ht)
  generalize J.select g p.config p.history ev = ts at hsel hloc
  generalize c.select g p'.config p'.history ev = ts' at hsel
  have keeps : ∀ t ∈ ts', P.Keeps q t := fun t ht => by
    have htl := hsel.2 t ht
    rcases hloc _ ((hsel.mem htl).2 ht) with ⟨u, hu, e, hk⟩ | ⟨h', -⟩
    · rwa [P.inj t u htl hu e]
    · rw [P.own_tr htl] at h'
      cases h'
  -- The exits.
  have hex : ∀ y, y < n → (y + k ∈ J.exitSet p.config p.history (ts.map J.tr) ↔
      y ∈ c.exitSet p'.config p'.history (ts'.map c.tr)) := by
    intro y hy
    have split' : ∀ (d : Chart) (cfg : List Nat) (r : Record) (l : List Nat) (x : Nat),
        x ∈ d.exitSet cfg r (l.map d.tr) ↔ ∃ t ∈ l, x ∈ d.exitSet cfg r [d.tr t] := by
      intro d cfg r l x
      rw [mem_exitSet]
      simp only [List.mem_map, mem_exitSet_one]
      exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ => ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ => ⟨_, ⟨t, ht, rfl⟩, h⟩⟩
    rw [split', split']
    constructor
    · rintro ⟨t, ht, hx⟩
      rcases hloc t ht with ⟨u, hu, rfl, hk⟩ | ⟨-, ha⟩
      · obtain ⟨z, _, e, hz⟩ := (exitSet_keeps hJ hc h hu hk _).1 hx
        obtain rfl : y = z := by omega
        exact ⟨u, (hsel.mem hu).1 ht, hz⟩
      · exact absurd hx (exitSet_away hJ h ha hy)
    · rintro ⟨t, ht, hx⟩
      have htl := hsel.2 t ht
      exact ⟨τ t, (hsel.mem htl).2 ht,
        (exitSet_keeps hJ hc h htl (keeps t ht) _).2 ⟨y, hy, rfl, hx⟩⟩
  obtain ⟨x1, x2, x3⟩ := J.exitStates_config p
    (J.exitSet p.config p.history (ts.map J.tr)) (h.sorted.imp Nat.ne_of_lt)
  obtain ⟨y1, y2, y3⟩ := c.exitStates_config p'
    (c.exitSet p'.config p'.history (ts'.map c.tr)) (h.sorted'.imp Nat.ne_of_lt)
  -- The records after the exits.
  have hrec : P.Holds
      (J.recordExits p.config p.history (J.exitSet p.config p.history (ts.map J.tr)).reverse)
      (c.recordExits p'.config p'.history
        (c.exitSet p'.config p'.history (ts'.map c.tr)).reverse) := by
    refine ⟨fun x hx => ?_, c.recordExits_below hc _ h.record.below _⟩
    have hget : p.history.get? (x + k) = (p'.history.get? x).map (List.map (· + k)) :=
      h.record.get x hx
    rw [J.recordExits_get? hJ, c.recordExits_get? hc, P.isHistory_eq hx]
    cases hh : c.isHistory x
    · simpa using hget
    · obtain ⟨a, ha⟩ := c.hist_parent hc (P.lt_size hx) hh
      have han := Nat.lt_trans (c.parent_lt hc ha) hx
      have hrecord : J.recordOf p.config (a + k) (x + k) = (c.recordOf p'.config a x).map (· + k) :=
        recordOf_eq hJ h han hx
      simp only [(P.parent x a hx).2 ha, ha, Option.some.injEq, exists_eq_left', true_and,
        List.mem_reverse, hex a han, Option.map_some, hrecord]
      split
      · rfl
      · exact hget
  have hbelow := J.recordExits_below hJ p.config h.below
    (J.exitSet p.config p.history (ts.map J.tr)).reverse
  -- The entry.
  have hent : P.Sees
      (J.entrySet (J.recordExits p.config p.history
        (J.exitSet p.config p.history (ts.map J.tr)).reverse) ((ts.map J.tr).filterMap (fun t =>
          if t.targets.isEmpty then none else (J.domain p.history t).map (t, ·))))
      (c.entrySet (c.recordExits p'.config p'.history
        (c.exitSet p'.config p'.history (ts'.map c.tr)).reverse) ((ts'.map c.tr).filterMap (fun t =>
          if t.targets.isEmpty then none else (c.domain p'.history t).map (t, ·)))) := by
    rw [entrySet_eq, entrySet_eq]
    refine foldl_part (R := P.Sees) hsel.1 (fun e e' t ht he =>
      enterOne_keeps hJ hc h.record hrec (hsel.2 t ht) (keeps t ht) he) (fun e e' t ht hto he => ?_)
      Sees.nil
    rcases hloc t ht with ⟨u, hu, rfl, -⟩ | ⟨-, ha⟩
    · rw [P.own_tr hu] at hto
      cases hto
    · exact enterOne_away hJ h.below hbelow ha he
  refine ⟨hex, ?_, ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, x2 h.sorted, y2 h.sorted', ?_, ?_⟩⟩
  · rw [x3, y3]
    exact hent
  · exact h.config.1 y ((y1 y).1 hy).1
  · exact (x1 _).trans (Iff.trans (and_congr (h.config.2 y hy) (not_congr (hex y hy))) (y1 y).symm)
  · rw [Run.pair, Run.pair, x3, y3]
    exact hrec
  · rw [Run.pair, x3]
    exact hbelow

/-- **A microstep seen inside the part.** While no transition `J` enables
crosses the boundary of the part, the microstep `J` takes is, inside the
part, the microstep `c` takes with the same event and the same guards. Where
`c` selects nothing, that is no change. -/
theorem microstep_shadow (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} {p p' : Run}
    (h : P.Shadow p.pair p'.pair) {q : Nat} {g : Guards} {ev : Option String}
    (hl : ∀ t ∈ J.enabled g p.config ev, P.Local q t) :
    P.Shadow
      (J.microstepCore p ev (J.select g p.config p.history ev)).pair
      (c.microstepCore p' ev (c.select g p'.config p'.history ev)).pair := by
  obtain ⟨-, hent, hleft⟩ := microstep_facts hJ hc h hl
  obtain ⟨f1, f2, f3⟩ := J.microstepCore_facts p ev (J.select g p.config p.history ev)
  obtain ⟨g1, g2, g3⟩ := c.microstepCore_facts p' ev (c.select g p'.config p'.history ev)
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, f3 hleft.sorted, g3 hleft.sorted', ?_, ?_⟩
  · exact ((g2 y).1 hy).elim (hleft.config.1 y) (hent.states.1 y)
  · exact (f2 _).trans (Iff.trans (or_congr (hleft.config.2 y hy) (hent.states.2 y hy)) (g2 y).symm)
  · rw [Run.pair, Run.pair, f1, g1]
    exact hleft.record
  · rw [Run.pair, f1]
    exact hleft.below

end Embeds

end Chart
end ScxmlCore
