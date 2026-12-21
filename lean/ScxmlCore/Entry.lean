import ScxmlCore.Targets

/-!
# What the entry procedures enter

`addDescendantStatesToEnter` from a state `s` whose subtree holds nothing
entered yet enters `s` and a legal configuration below it (`Chart.Rooted`).

The entry of a list of targets apart from each other below a domain
descends into the targets, then adds their ancestors up to the domain. It
enters a legal configuration below the domain (`Chart.LegalBelow`): exactly
one child of the domain, and below it every compound state with one child
and every parallel state with all of its regions.
-/

namespace ScxmlCore

/-- A fold that keeps a property of the prefix it has read. -/
theorem foldl_pre {α β : Type} (P : List α → β → Prop) {f : β → α → β} (l : List α) :
    ∀ (pre : List α) (b : β), P pre b →
      (∀ pre' x rest b, pre ++ l = pre' ++ x :: rest → P pre' b → P (pre' ++ [x]) (f b x)) →
      P (pre ++ l) (l.foldl f b) := by
  induction l with
  | nil => intro pre b h _; simpa using h
  | cons x l ih =>
    intro pre b h step
    have := ih (pre ++ [x]) (f b x) (step pre x l b rfl h) (fun pre' y rest b e =>
        step pre' y rest b
      (by simpa using e))
    simpa using this

theorem takeWhile_of_all {p : Nat → Bool} :
    ∀ {l : List Nat}, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.takeWhile_cons, ite_eq_left (h x (by simp)), takeWhile_of_all fun y hy =>
        h y (by simp [hy])]

theorem takeWhile_ne_iff {b x : Nat} :
    ∀ {l : List Nat}, l.Pairwise (· > ·) → b ∈ l →
      (x ∈ l.takeWhile (· != b) ↔ x ∈ l ∧ b < x)
  | [], _, hb => by simp at hb
  | y :: l, hl, hb => by
    rw [List.pairwise_cons] at hl
    by_cases hy : y = b
    · subst hy
      simp only [List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
        List.not_mem_nil, false_iff, not_and, List.mem_cons]
      rintro (rfl | hx)
      · omega
      · have := hl.1 x hx; omega
    · have hbl : b ∈ l := by simpa [Ne.symm hy] using hb
      simp only [List.takeWhile_cons, bne_iff_ne, ne_eq, hy, not_false_eq_true, ite_true,
        List.mem_cons, takeWhile_ne_iff hl.2 hbl]
      have := hl.1 b hbl
      constructor
      · rintro (rfl | ⟨hx, hbx⟩)
        · exact ⟨Or.inl rfl, this⟩
        · exact ⟨Or.inr hx, hbx⟩
      · rintro ⟨rfl | hx, hbx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hbx⟩

namespace Chart

variable (c : Chart)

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

/-- The proper ancestors of `t` that `addAncestorStatesToEnter` enters, up to
`B` and within the domain: those inside `B`. -/
theorem mem_ancestorsWithin_iff {t : Nat} {B dom : Dom} (ht : c.inside t B = true)
    (hB : B = dom ∨ ∃ b, B = .state b ∧ c.inside b dom = true) {a : Nat} :
    a ∈ c.ancestorsWithin t B dom ↔ a ∈ c.ancestors t ∧ c.inside a B = true := by
  have hpa : ∀ a, a ∈ c.properAncestors t B ↔ a ∈ c.ancestors t ∧ c.inside a B = true := by
    intro a
    cases B with
    | root => simp [properAncestors, inside]
    | state b =>
      have htb : c.isDescendant t b = true := ht
      have hbt : (b == t || c.isDescendant b t) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact ⟨fun e => by subst e; simp [c.not_desc_self] at htb,
          c.not_desc_of_under (Or.inr htb)⟩
      simp only [properAncestors, hbt, Bool.false_eq_true, ite_false, inside]
      rw [takeWhile_ne_iff (c.ancestors_pairwise t) (c.isDescendant_iff.1 htb)]
      constructor
      · rintro ⟨ha, hba⟩
        refine ⟨ha, ?_⟩
        rcases c.ancestors_comparable ha (c.isDescendant_iff.1 htb) with rfl | e | e
        · omega
        · exact absurd (c.lt_of_mem_ancestors e) (by omega)
        · exact c.isDescendant_iff.2 e
      · rintro ⟨ha, hab⟩
        exact ⟨ha, c.lt_of_isDescendant hab⟩
  unfold ancestorsWithin
  rw [takeWhile_of_all ?_, hpa]
  intro a ha
  obtain ⟨-, hab⟩ := (hpa a).1 ha
  rcases hB with rfl | ⟨b, rfl, hbd⟩
  · exact hab
  · exact c.inside_trans hab hbd

/-! ## Legal below a state and below a domain -/

/-- The states of `E` in the subtree of `s`: `s` itself, and below it a legal
configuration of which `s` is the root. -/
structure Rooted (E : List Nat) (s : Nat) : Prop where
  root : s ∈ E
  states : ∀ x ∈ E, c.Under x s → x < c.size ∧ c.isHistory x = false
  parent : ∀ x ∈ E, c.isDescendant x s = true → ∀ p, c.parent x = some p → p ∈ E
  compound : ∀ x ∈ E, c.Under x s → c.isCompound x = true →
    ∃ y ∈ c.childStates x, y ∈ E ∧ ∀ z ∈ c.childStates x, z ∈ E → z = y
  parallel : ∀ x ∈ E, c.Under x s → c.isParallel x = true → ∀ y ∈ c.childStates x, y ∈ E

/-- `Rooted` reads only the subtree. -/
theorem Rooted.congr (hwf : c.WF) {E E' : List Nat} {s : Nat} (h : c.Rooted E s)
    (he : ∀ x, c.Under x s → (x ∈ E ↔ x ∈ E')) : c.Rooted E' s := by
  have child : ∀ {x y}, c.Under x s → y ∈ c.childStates x → c.Under y s := fun hx hy =>
    Under.trans c (Or.inr (c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hy).1)) hx
  refine ⟨(he s (Under.refl c s)).1 h.root, fun x hx hu => h.states x ((he x hu).2 hx) hu,
    fun x hx hd p hp => ?_, fun x hx hu hc => ?_, fun x hx hu hp y hy => ?_⟩
  · have hpu : c.Under p s := by
      obtain ⟨q, hq, -, hu⟩ := c.isDescendant_iff_parent.1 hd
      rw [hp] at hq
      cases hq
      exact hu
    exact (he p hpu).1 (h.parent x ((he x (Or.inr hd)).2 hx) hd p hp)
  · obtain ⟨y, hy, hyE, hu'⟩ := h.compound x ((he x hu).2 hx) hu hc
    exact ⟨y, hy, (he y (child hu hy)).1 hyE, fun z hz hzE => hu' z hz ((he z (child hu hz)).2 hzE)⟩
  · exact (he y (child hu hy)).1 (h.parallel x ((he x hu).2 hx) hu hp y hy)

/-- `x` is a child of the domain `d`: a top-level state for the root. -/
def domChild : Dom → Nat → Prop
  | .root, x => c.parent x = none
  | .state b, x => c.parent x = some b

/-- The states of `E` inside the domain `d` form a legal configuration below
it, holding exactly one child of `d`. -/
structure LegalBelow (E : List Nat) (d : Dom) : Prop where
  states : ∀ x ∈ E, c.inside x d = true → x < c.size ∧ c.isHistory x = false
  parent : ∀ x ∈ E, c.inside x d = true → ∀ p, c.parent x = some p → p ∈ E ∨ d = .state p
  compound : ∀ x ∈ E, c.inside x d = true → c.isCompound x = true →
    ∃ y ∈ c.childStates x, y ∈ E ∧ ∀ z ∈ c.childStates x, z ∈ E → z = y
  parallel : ∀ x ∈ E, c.inside x d = true → c.isParallel x = true →
    ∀ y ∈ c.childStates x, y ∈ E
  one : ∃ x ∈ E, c.inside x d = true ∧ c.domChild d x ∧
    ∀ y ∈ E, c.inside y d = true → c.domChild d y → y = x

/-! ## The specifications -/

/-- What `addDesc` at `fuel` does from a state whose subtree holds nothing
entered: it keeps what was entered, adds only states of the subtree, and
the subtree is then rooted at the state. -/
def DescSpec (r : Record) (dom : Dom) (fuel : Nat) : Prop :=
  ∀ (s : Nat) (e : Entering), s < c.size → c.isHistory s = false → c.inside s dom = true →
    2 * (c.size - s) < fuel → (∀ x ∈ e.states, ¬c.Under x s) →
    (∀ x ∈ e.states, x ∈ (c.addDesc r dom fuel s e).states) ∧
    (∀ x ∈ (c.addDesc r dom fuel s e).states, x ∈ e.states ∨ c.Under x s) ∧
    c.Rooted (c.addDesc r dom fuel s e).states s

/-- The least position inside a domain. -/
def bnd : Dom → Nat
  | .root => 0
  | .state b => b + 1

theorem bnd_le {x : Nat} {d : Dom} (h : c.inside x d = true) : bnd d ≤ x := by
  cases d with
  | root => exact Nat.zero_le _
  | state b => exact c.lt_of_isDescendant h

/-- The conditions of an entry of the list `T` below `B` from the states
`E0`: `B` is the root or a compound state, the targets are distinct, there
is one, they are apart from each other, they are states of the chart inside
`B` and not history states, and nothing of `E0` is inside `B`. -/
structure ListCtx (B : Dom) (T E0 : List Nat) : Prop where
  kind : B = .root ∨ ∃ b, B = .state b ∧ c.isCompound b = true
  nodup : T.Nodup
  ne : T ≠ []
  compat : c.Compatible T
  tgt : ∀ t ∈ T, t < c.size ∧ c.isHistory t = false ∧ c.inside t B = true
  fresh : ∀ x ∈ E0, c.inside x B = false

/-- What the entry of a list does: after its descents and its ancestors, it
keeps what was entered, adds only states inside `B`, and what is inside `B`
is legal below `B`. -/
def ListSpec (r : Record) (dom : Dom) (fuel : Nat) : Prop :=
  ∀ (B : Dom) (T : List Nat) (e : Entering), c.ListCtx B T e.states →
    (B = dom ∨ ∃ b, B = .state b ∧ c.inside b dom = true) →
    2 * (c.size - bnd B) + 2 ≤ fuel →
    (∀ x ∈ e.states, x ∈ (T.foldl (fun e x => c.addAnc r dom fuel x B e)
      (T.foldl (fun e x => c.addDesc r dom fuel x e) e)).states) ∧
    (∀ x ∈ (T.foldl (fun e x => c.addAnc r dom fuel x B e)
      (T.foldl (fun e x => c.addDesc r dom fuel x e) e)).states,
        x ∈ e.states ∨ c.inside x B = true) ∧
    c.LegalBelow (T.foldl (fun e x => c.addAnc r dom fuel x B e)
      (T.foldl (fun e x => c.addDesc r dom fuel x e) e)).states B

/-! ## The descents of a list -/

theorem ListCtx.inside {B : Dom} {T E0 : List Nat} (h : c.ListCtx B T E0) {t x : Nat}
    (ht : t ∈ T) (hx : c.Under x t) : c.inside x B = true :=
  c.inside_of_under hx (h.tgt t ht).2.2

theorem ListCtx.disjoint {B : Dom} {T E0 : List Nat} (h : c.ListCtx B T E0) {t t' x : Nat}
    (ht : t ∈ T) (ht' : t' ∈ T) (hne : t ≠ t') (hx : c.Under x t) (hx' : c.Under x t') : False :=
  (h.compat t ht t' ht' hne).disjoint c hne hx hx'

theorem phase1 (hwf : c.WF) {r : Record} {dom : Dom} {fuel : Nat} (hD : c.DescSpec r dom fuel)
    {B : Dom} {T : List Nat} {e : Entering} (ctx : c.ListCtx B T e.states)
    (hdom : ∀ t ∈ T, c.inside t dom = true) (hfuel : ∀ t ∈ T, 2 * (c.size - t) < fuel) :
    (∀ x ∈ e.states, x ∈ (T.foldl (fun e x => c.addDesc r dom fuel x e) e).states) ∧
    (∀ x ∈ (T.foldl (fun e x => c.addDesc r dom fuel x e) e).states,
      x ∈ e.states ∨ ∃ t ∈ T, c.Under x t) ∧
    ∀ t ∈ T, c.Rooted (T.foldl (fun e x => c.addDesc r dom fuel x e) e).states t := by
  have := foldl_pre (fun pre (e' : Entering) =>
      (∀ x ∈ e.states, x ∈ e'.states) ∧
        (∀ x ∈ e'.states, x ∈ e.states ∨ ∃ t ∈ pre, c.Under x t) ∧
        ∀ t ∈ pre, c.Rooted e'.states t)
    (f := fun e x => c.addDesc r dom fuel x e) T [] e
    ⟨fun _ hx => hx, fun _ hx => Or.inl hx, by simp⟩ ?_
  · simpa using this
  intro pre x rest e' hsplit ⟨hkeep, hloc, hroot⟩
  simp only [List.nil_append] at hsplit
  have hxT : x ∈ T := by rw [hsplit]; simp
  have hxpre : x ∉ pre := by
    have := ctx.nodup
    rw [hsplit] at this
    exact fun hm => (List.nodup_append.1 this).2.2 x hm x (by simp) rfl
  have hpreT : ∀ t ∈ pre, t ∈ T := fun t ht => by rw [hsplit]; simp [ht]
  obtain ⟨hl, hnh, -⟩ := ctx.tgt x hxT
  obtain ⟨k, lo, ro⟩ := hD x e' hl hnh (hdom x hxT) (hfuel x hxT) (fun y hy hu => by
    rcases hloc y hy with hy | ⟨t, ht, hyt⟩
    · exact absurd (ctx.inside c hxT hu) (by rw [ctx.fresh y hy]; simp)
    · exact ctx.disjoint c (hpreT t ht) hxT (fun e => hxpre (e ▸ ht)) hyt hu)
  refine ⟨fun y hy => k y (hkeep y hy), fun y hy => ?_, fun t ht => ?_⟩
  · rcases lo y hy with hy | hy
    · rcases hloc y hy with hy | ⟨t, ht, hyt⟩
      · exact Or.inl hy
      · exact Or.inr ⟨t, by simp [ht], hyt⟩
    · exact Or.inr ⟨x, by simp, hy⟩
  · rcases List.mem_append.1 ht with ht | ht
    · refine (hroot t ht).congr c hwf fun y hy => ⟨k y, fun hy' => ?_⟩
      rcases lo y hy' with hy' | hy'
      · exact hy'
      · exact absurd (ctx.disjoint c (hpreT t ht) hxT (fun e => hxpre (e ▸ ht)) hy hy') id
    · rw [List.mem_singleton.1 ht]
      exact ro

/-! ## The ancestors of a list -/

/-- A region of a parallel ancestor of a target that no target lies in,
entered by default: rooted at it. -/
def Region (B : Dom) (T E : List Nat) (ch : Nat) : Prop :=
  ∃ a, c.parent ch = some a ∧ c.isParallel a = true ∧ c.isHistory ch = false ∧
    c.inside a B = true ∧ (∃ t ∈ T, a ∈ c.ancestors t) ∧ (∀ t ∈ T, ¬c.Under t ch) ∧
    c.Rooted E ch

/-- The invariant of the ancestors' pass: what was entered before is kept,
what is added lies inside `B`, the subtree of each target is rooted at it,
and each state added is in the subtree of a target, an ancestor of one, or
in a region entered by default. -/
structure Phase2 (B : Dom) (T E0 E : List Nat) : Prop where
  keep : ∀ x ∈ E0, x ∈ E
  within : ∀ x ∈ E, x ∈ E0 ∨ c.inside x B = true
  targets : ∀ t ∈ T, c.Rooted E t
  source : ∀ x ∈ E, c.inside x B = true →
    (∃ t ∈ T, c.Under x t) ∨ (∃ t ∈ T, x ∈ c.ancestors t) ∨
      (∃ ch, c.Region B T E ch ∧ c.Under x ch)

theorem parent_under {x p s : Nat} (hx : c.isDescendant x s = true) (hp : c.parent x = some p) :
    c.Under p s := by
  obtain ⟨q, hq, -, hu⟩ := c.isDescendant_iff_parent.1 hx
  rw [hp] at hq
  cases hq
  exact hu

/-- An ancestor of a target lies in no target's subtree. -/
theorem ListCtx.anc_not_under {B : Dom} {T E0 : List Nat} (h : c.ListCtx B T E0) {t t' a : Nat}
    (ht : t ∈ T) (ht' : t' ∈ T) (ha : a ∈ c.ancestors t) (hu : c.Under a t') : False := by
  have htd : c.isDescendant t t' = true := c.desc_of_desc_under (c.isDescendant_iff.2 ha) hu
  by_cases e : t = t'
  · subst e
    have := hu.le
    have := c.lt_of_mem_ancestors ha
    omega
  · exact h.disjoint c ht ht' e (Under.refl c t) (Or.inr htd)

theorem Region.anc {B : Dom} {T E : List Nat} {ch t a : Nat} (hr : c.Region B T E ch)
    (ht : t ∈ T) (ha : a ∈ c.ancestors t) (hu : c.Under a ch) : False := by
  obtain ⟨-, -, -, -, -, -, hnot, -⟩ := hr
  exact hnot t ht (Under.trans c (Or.inr (c.isDescendant_iff.2 ha)) hu)

/-- No state lies in a region and in a target's subtree. -/
theorem Region.not_target {B : Dom} {T E0 E : List Nat} (ctx : c.ListCtx B T E0) {ch t x : Nat}
    (hr : c.Region B T E ch) (ht : t ∈ T) (hx : c.Under x ch) (hxt : c.Under x t) : False := by
  obtain ⟨a, hpa, -, -, -, ⟨t0, ht0, ha⟩, hnot, -⟩ := hr
  rcases c.under_comparable hx hxt with h | h
  · rcases h with e | h
    · exact hnot t ht (e ▸ Under.refl c _)
    · exact ctx.anc_not_under c ht0 ht ha (c.parent_under h hpa)
  · exact hnot t ht h

/-- Two regions are the same or disjoint. -/
theorem Region.disjoint {B : Dom} {T E : List Nat} {ch1 ch2 x : Nat} (h1 : c.Region B T E ch1)
    (h2 : c.Region B T E ch2) (hne : ch1 ≠ ch2) (hx1 : c.Under x ch1) (hx2 : c.Under x ch2) :
    False := by
  obtain ⟨a1, hpa1, -, -, -, ⟨t1, ht1, ha1⟩, -, -⟩ := id h1
  obtain ⟨a2, hpa2, -, -, -, ⟨t2, ht2, ha2⟩, -, -⟩ := id h2
  rcases c.under_comparable hx1 hx2 with (h | h) | (h | h)
  · exact hne h
  · exact h2.anc c ht1 ha1 (c.parent_under h hpa1)
  · exact hne h.symm
  · exact h1.anc c ht2 ha2 (c.parent_under h hpa2)

theorem Region.congr (hwf : c.WF) {B : Dom} {T E E' : List Nat} {ch : Nat}
    (hr : c.Region B T E ch) (he : ∀ x, c.Under x ch → (x ∈ E ↔ x ∈ E')) :
    c.Region B T E' ch := by
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7⟩ := hr
  exact ⟨a, h1, h2, h3, h4, h5, h6, h7.congr c hwf he⟩

theorem Phase2.congr (hwf : c.WF) {B : Dom} {T E0 E E' : List Nat} (h : c.Phase2 B T E0 E)
    (he : ∀ x, x ∈ E ↔ x ∈ E') : c.Phase2 B T E0 E' := by
  refine ⟨fun x hx => (he x).1 (h.keep x hx), fun x hx => h.within x ((he x).2 hx),
    fun t ht => (h.targets t ht).congr c hwf fun x _ => he x, fun x hx hi => ?_⟩
  rcases h.source x ((he x).2 hx) hi with h1 | h1 | ⟨ch, hr, hu⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨ch, hr.congr c hwf fun y _ => he y, hu⟩)

/-- Entering an ancestor of a target keeps the invariant. -/
theorem Phase2.insert_anc (hwf : c.WF) {B : Dom} {T E0 E : List Nat} (ctx : c.ListCtx B T E0)
    (h : c.Phase2 B T E0 E) {t a : Nat} (ht : t ∈ T) (ha : a ∈ c.ancestors t)
    (hai : c.inside a B = true) : c.Phase2 B T E0 (ins a E) := by
  have mono : ∀ x ∈ E, x ∈ ins a E := fun x hx => mem_ins.2 (Or.inr hx)
  have back : ∀ x, x ∈ ins a E → x ≠ a → x ∈ E := fun x hx hne => by
    rcases mem_ins.1 hx with e | hx
    · exact absurd e hne
    · exact hx
  refine ⟨fun x hx => mono x (h.keep x hx), fun x hx => ?_, fun t' ht' => ?_, fun x hx hi => ?_⟩
  · by_cases e : x = a
    · exact Or.inr (e ▸ hai)
    · exact h.within x (back x hx e)
  · refine (h.targets t' ht').congr c hwf fun x hu => ⟨mono x, fun hx => ?_⟩
    by_cases e : x = a
    · subst e; exact absurd (ctx.anc_not_under c ht ht' ha hu) id
    · exact back x hx e
  · by_cases e : x = a
    · subst e; exact Or.inr (Or.inl ⟨t, ht, ha⟩)
    · rcases h.source x (back x hx e) hi with h1 | h1 | ⟨ch, hr, hu⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · refine Or.inr (Or.inr ⟨ch, hr.congr c hwf fun y hy => ⟨mono y, fun hy' => ?_⟩, hu⟩)
        by_cases e' : y = a
        · subst e'; exact absurd (hr.anc c ht ha hy) id
        · exact back y hy' e'

theorem addDesc_atomic {r : Record} {dom : Dom} {g s : Nat} {e : Entering}
    (hs : c.isAtomic s = true) : (c.addDesc r dom (g + 1) s e).states = ins s e.states := by
  rcases c.kind_cases s with ⟨-, h1, h2, h3⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · rw [addDesc]; simp [h1, h2, h3]
  all_goals simp_all

/-- A region of a parallel ancestor of a target, entered by default unless
something below it was entered, keeps the invariant, and afterwards it is
entered or lies above a target. -/
theorem Phase2.region (hwf : c.WF) {r : Record} {dom : Dom} {g : Nat} (hD : c.DescSpec r dom g)
    {B : Dom} {T E0 : List Nat} (ctx : c.ListCtx B T E0) {e : Entering}
    (h : c.Phase2 B T E0 e.states) {t a ch : Nat} (ht : t ∈ T) (ha : a ∈ c.ancestors t)
    (hai : c.inside a B = true) (hpar : c.isParallel a = true) (hch : ch ∈ c.childStates a)
    (hdom : c.inside a dom = true) (hfuel : 2 * (c.size - bnd B) + 1 ≤ g) :
    c.Phase2 B T E0 (if e.states.any (fun x => c.isDescendant x ch) then e
        else c.addDesc r dom g ch e).states ∧
      (∀ x ∈ e.states, x ∈ (if e.states.any (fun x => c.isDescendant x ch) then e
        else c.addDesc r dom g ch e).states) ∧
      (ch ∈ (if e.states.any (fun x => c.isDescendant x ch) then e
        else c.addDesc r dom g ch e).states ∨ ∃ t' ∈ T, c.Under t' ch) := by
  obtain ⟨hpa, hnh⟩ := (c.mem_childStates_iff hwf).1 hch
  have hcha : c.isDescendant ch a = true := c.isDescendant_of_parent hwf hpa
  have hchi : c.inside ch B = true := c.inside_trans hcha hai
  have hchl : ch < c.size := c.lt_size_of_parent hpa
  -- A state of `e` at or below `ch` is above a target or `ch` is a region of `e`.
  have below : ∀ x ∈ e.states, c.Under x ch →
      (∃ t' ∈ T, c.Under t' ch) ∨ c.Rooted e.states ch := by
    intro x hx hu
    rcases h.source x hx (c.inside_of_under hu hchi) with ⟨t', ht', hxt⟩ | ⟨t', ht', hxa⟩ |
      ⟨ch', hr, hxc⟩
    · rcases c.under_comparable hu hxt with (e1 | e1) | e1
      · exact Or.inl ⟨t', ht', e1 ▸ Under.refl c _⟩
      · exact absurd (ctx.anc_not_under c ht ht' ha (c.parent_under e1 hpa)) id
      · exact Or.inl ⟨t', ht', e1⟩
    · exact Or.inl ⟨t', ht', Under.trans c (Or.inr (c.isDescendant_iff.2 hxa)) hu⟩
    · rcases c.under_comparable hu hxc with (e1 | e1) | e1
      · subst e1; obtain ⟨-, -, -, -, -, -, -, hro⟩ := hr; exact Or.inr hro
      · exact absurd (hr.anc c ht ha (c.parent_under e1 hpa)) id
      · obtain ⟨a', hpa', -, -, -, ⟨t'', ht'', ha'⟩, -, -⟩ := id hr
        rcases e1 with e1 | e1
        · subst e1; obtain ⟨-, -, -, -, -, -, -, hro⟩ := hr; exact Or.inr hro
        · exact Or.inl ⟨t'', ht'', Under.trans c (Or.inr (c.isDescendant_iff.2 ha'))
            (c.parent_under e1 hpa')⟩
  split
  · rename_i hskip
    obtain ⟨x, hx, hxd⟩ := List.any_eq_true.1 hskip
    refine ⟨h, fun _ hx => hx, ?_⟩
    rcases below x hx (Or.inr hxd) with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1.root
  · rename_i hskip
    have nodesc : ∀ x ∈ e.states, c.isDescendant x ch = false := fun x hx =>
      Bool.eq_false_iff.2 fun hd => hskip (List.any_eq_true.2 ⟨x, hx, hd⟩)
    have hgpos : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨g', rfl⟩ := hgpos
    by_cases hin : ch ∈ e.states
    · -- Then `ch` is atomic and entering it changes nothing.
      have hro : c.Rooted e.states ch := by
        rcases below ch hin (Under.refl c _) with ⟨t', ht', hu⟩ | hro
        · rcases hu with e1 | e1
          · exact e1 ▸ h.targets t' ht'
          · simp [nodesc t' (h.targets t' ht').root] at e1
        · exact hro
      have hat : c.isAtomic ch = true := by
        rcases c.kind_cases ch with ⟨h1, -⟩ | ⟨hc, -⟩ | ⟨hp, -⟩ | ⟨hh, -⟩
        · exact h1
        · obtain ⟨y, hy, hyE, -⟩ := hro.compound ch hin (Under.refl c _) hc
          exact absurd (c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hy).1)
            (by rw [nodesc y hyE]; simp)
        · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _
            (c.childStates_ne_nil hwf hchl (Or.inr hp))
          have := nodesc y (hro.parallel ch hin (Under.refl c _) hp y hy)
          simp [c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hy).1] at this
        · simp [hh] at hnh
      rw [c.addDesc_atomic hat]
      have he : ∀ x, x ∈ e.states ↔ x ∈ ins ch e.states := fun x => by
        rw [mem_ins]
        exact ⟨Or.inr, fun h' => h'.elim (fun e1 => e1 ▸ hin) id⟩
      exact ⟨h.congr c hwf he, fun x hx => (he x).1 hx, Or.inl ((he ch).1 hin)⟩
    · have hfresh : ∀ x ∈ e.states, ¬c.Under x ch := fun x hx hu => by
        rcases hu with e1 | e1
        · exact hin (e1 ▸ hx)
        · simp [nodesc x hx] at e1
      have hchd : c.inside ch dom = true := c.inside_trans hcha hdom
      obtain ⟨k, lo, ro⟩ := hD ch e hchl hnh hchd (by
        have := c.bnd_le hchi; omega) hfresh
      obtain ⟨E', hE'⟩ : ∃ E', (c.addDesc r dom (g' + 1) ch e).states = E' := ⟨_, rfl⟩
      rw [hE'] at k lo ro ⊢
      have notT : ∀ t' ∈ T, ¬c.Under t' ch := fun t' ht' hu => by
        rcases hu with e1 | e1
        · exact hin (e1 ▸ (h.targets t' ht').root)
        · simp [nodesc t' (h.targets t' ht').root] at e1
      -- A new state is in the subtree of `ch`, which meets no target's subtree
      -- and no other region.
      have newIn : ∀ x ∈ E', x ∉ e.states → c.Under x ch := fun x hx hn =>
        (lo x hx).resolve_left hn
      have regionNew : c.Region B T E' ch := ⟨a, hpa, hpar, hnh, hai, ⟨t, ht, ha⟩, notT, ro⟩
      refine ⟨⟨fun x hx => k x (h.keep x hx), fun x hx => ?_, fun t' ht' => ?_,
        fun x hx hi => ?_⟩, k, Or.inl ro.root⟩
      · by_cases hxe : x ∈ e.states
        · exact h.within x hxe
        · exact Or.inr (c.inside_of_under (newIn x hx hxe) hchi)
      · refine (h.targets t' ht').congr c hwf fun x hu => ⟨k x, fun hx => ?_⟩
        refine Classical.byContradiction fun hxe => ?_
        have hxc := newIn x hx hxe
        rcases c.under_comparable hxc hu with (e1 | e1) | e1
        · exact notT t' ht' (e1 ▸ Under.refl c _)
        · exact ctx.anc_not_under c ht ht' ha (c.parent_under e1 hpa)
        · exact notT t' ht' e1
      · by_cases hxe : x ∈ e.states
        · rcases h.source x hxe hi with h1 | h1 | ⟨ch', hr, hu⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · refine Or.inr (Or.inr ⟨ch', hr.congr c hwf fun y hy => ⟨k y, fun hy' => ?_⟩, hu⟩)
            refine Classical.byContradiction fun hye => ?_
            have hyc := newIn y hy' hye
            obtain ⟨-, -, -, -, -, -, -, hro'⟩ := id hr
            rcases c.under_comparable hyc hy with (e1 | e1) | (e1 | e1)
            · exact hin (e1 ▸ hro'.root)
            · exact hr.anc c ht ha (c.parent_under e1 hpa)
            · exact hin (e1 ▸ hro'.root)
            · simp [nodesc ch' hro'.root] at e1
        · exact Or.inr (Or.inr ⟨ch, regionNew, newIn x hx hxe⟩)

/-- An ancestor of a target that the pass has finished: it is entered, and
each region of it, when it is a parallel state, is entered or lies above a
target. -/
def Done (T E : List Nat) (a : Nat) : Prop :=
  a ∈ E ∧
    (c.isParallel a = true → ∀ ch ∈ c.childStates a, ch ∈ E ∨ ∃ t ∈ T, c.Under t ch)

theorem Done.mono {T E E' : List Nat} {a : Nat} (h : c.Done T E a) (hs : ∀ x ∈ E, x ∈ E') :
    c.Done T E' a :=
  ⟨hs a h.1, fun hp ch hch => (h.2 hp ch hch).imp_left (hs ch)⟩

/-- `addAncestorStatesToEnter` for one target keeps the invariant and
finishes every ancestor of the target inside `B`. -/
theorem Phase2.ancestorsPass (hwf : c.WF) {r : Record} {dom : Dom} {g : Nat} (hD : c.DescSpec r dom g)
    {B : Dom} {T E0 : List Nat} (ctx : c.ListCtx B T E0)
    (hB : B = dom ∨ ∃ b, B = .state b ∧ c.inside b dom = true)
    (hfuel : 2 * (c.size - bnd B) + 1 ≤ g) {e : Entering} (h : c.Phase2 B T E0 e.states)
    {t : Nat} (ht : t ∈ T) :
    c.Phase2 B T E0 (c.addAnc r dom (g + 1) t B e).states ∧
      (∀ x ∈ e.states, x ∈ (c.addAnc r dom (g + 1) t B e).states) ∧
      ∀ a ∈ c.ancestors t, c.inside a B = true →
          c.Done T (c.addAnc r dom (g + 1) t B e).states a := by
  have hti := (ctx.tgt t ht).2.2
  have hdomOf : ∀ {x}, c.inside x B = true → c.inside x dom = true := fun hx => by
    rcases hB with rfl | ⟨b, rfl, hbd⟩
    · exact hx
    · exact c.inside_trans hx hbd
  rw [addAnc]
  have key := foldl_pre (fun pre (e' : Entering) => c.Phase2 B T E0 e'.states ∧
      (∀ x ∈ e.states, x ∈ e'.states) ∧ ∀ a ∈ pre, c.Done T e'.states a)
    (f := fun e a =>
      let e := { e with states := ins a e.states }
      if c.isParallel a then
        (c.childStates a).foldl (fun e ch =>
          if e.states.any (fun x => c.isDescendant x ch) then e
          else c.addDesc r dom g ch e) e
      else e)
    (c.ancestorsWithin t B dom) [] e ⟨h, fun _ hx => hx, by simp⟩ ?_
  · simp only [List.nil_append] at key
    refine ⟨key.1, key.2.1, fun a ha hai => key.2.2 a ((c.mem_ancestorsWithin_iff hti hB).2 ⟨ha,
        hai⟩)⟩
  intro pre x rest e' hsplit ⟨h', hk, hdone⟩
  simp only [List.nil_append] at hsplit
  have hxL : x ∈ c.ancestorsWithin t B dom := by rw [hsplit]; simp
  obtain ⟨hxa, hxi⟩ := (c.mem_ancestorsWithin_iff hti hB).1 hxL
  have h1 : c.Phase2 B T E0 (ins x e'.states) := h'.insert_anc c hwf ctx ht hxa hxi
  have k1 : ∀ y ∈ e'.states, y ∈ ins x e'.states := fun y hy => mem_ins.2 (Or.inr hy)
  dsimp only
  split
  · rename_i hpar
    have inner := foldl_pre (fun pre (e'' : Entering) => c.Phase2 B T E0 e''.states ∧
        (∀ y ∈ ins x e'.states, y ∈ e''.states) ∧
        ∀ ch ∈ pre, ch ∈ e''.states ∨ ∃ t' ∈ T, c.Under t' ch)
      (f := fun e ch => if e.states.any (fun x => c.isDescendant x ch) then e
        else c.addDesc r dom g ch e)
      (c.childStates x) [] { e' with states := ins x e'.states }
      ⟨h1, fun _ hy => hy, by simp⟩ (fun pre' ch rest' e'' hs ⟨hp, hk', hch⟩ => by
        simp only [List.nil_append] at hs
        have hchx : ch ∈ c.childStates x := by rw [hs]; simp
        obtain ⟨p1, p2, p3⟩ := hp.region c hwf hD ctx ht hxa hxi hpar hchx (hdomOf hxi) hfuel
        refine ⟨p1, fun y hy => p2 y (hk' y hy), fun ch' hch' => ?_⟩
        rcases List.mem_append.1 hch' with hch' | hch'
        · exact (hch ch' hch').imp_left (p2 ch')
        · rw [List.mem_singleton.1 hch']; exact p3)
    simp only [List.nil_append] at inner
    obtain ⟨i1, i2, i3⟩ := inner
    refine ⟨i1, fun y hy => i2 y (k1 y (hk y hy)), fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact (hdone a ha).mono c fun y hy => i2 y (k1 y hy)
    · rw [List.mem_singleton.1 ha]
      exact ⟨i2 x (mem_ins.2 (Or.inl rfl)), fun _ ch hch => i3 ch hch⟩
  · rename_i hpar
    refine ⟨h1, fun y hy => k1 y (hk y hy), fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact (hdone a ha).mono c k1
    · rw [List.mem_singleton.1 ha]
      exact ⟨mem_ins.2 (Or.inl rfl), fun hp => absurd hp hpar⟩

theorem anc_facts (hwf : c.WF) {t a : Nat} (ht : t < c.size) (ha : a ∈ c.ancestors t) :
    a < c.size ∧ c.isHistory a = false := by
  obtain ⟨ch, hch, -⟩ := c.exists_child_toward (c.isDescendant_iff.2 ha)
  exact ⟨Nat.lt_trans (c.lt_of_mem_ancestors ha) ht,
    (c.parent_facts hwf (c.lt_size_of_parent hch) hch).2.1⟩

/-- The parent of a state inside `B` is inside `B` or is `B`. -/
theorem parent_inside {x p : Nat} {B : Dom} (hx : c.inside x B = true) (hp : c.parent x = some p) :
    c.inside p B = true ∨ B = .state p := by
  cases B with
  | root => exact Or.inl rfl
  | state b =>
    rcases c.parent_under hx hp with rfl | h
    · exact Or.inr rfl
    · exact Or.inl h

/-- Once every ancestor of every target is finished, what is inside `B` is
legal below `B`. -/
theorem Phase2.legal (hwf : c.WF) {B : Dom} {T E0 E : List Nat} (ctx : c.ListCtx B T E0)
    (h : c.Phase2 B T E0 E)
    (hM : ∀ t ∈ T, ∀ a ∈ c.ancestors t, c.inside a B = true → c.Done T E a) :
    c.LegalBelow E B := by
  have ancIn : ∀ {t a}, t ∈ T → a ∈ c.ancestors t → c.inside a B = true → a ∈ E :=
    fun ht ha hai => (hM _ ht _ ha hai).1
  -- A state of `E` inside `B` that is a target, or above one.
  have aboveIn : ∀ {t y}, t ∈ T → c.Under t y → c.inside y B = true → y ∈ E := by
    intro t y ht hu hyi
    rcases hu with rfl | hu
    · exact (h.targets t ht).root
    · exact ancIn ht (c.isDescendant_iff.1 hu) hyi
  have nonHist : ∀ {t y}, t ∈ T → c.Under t y → y < c.size ∧ c.isHistory y = false := by
    intro t y ht hu
    rcases hu with rfl | hu
    · exact ⟨(ctx.tgt t ht).1, (ctx.tgt t ht).2.1⟩
    · exact c.anc_facts hwf (ctx.tgt t ht).1 (c.isDescendant_iff.1 hu)
  refine ⟨fun x hx hxi => ?_, fun x hx hxi p hp => ?_, fun x hx hxi hc => ?_,
    fun x hx hxi hpar => ?_, ?_⟩
  · rcases h.source x hx hxi with ⟨t, ht, hu⟩ | ⟨t, ht, ha⟩ |
      ⟨ch, ⟨-, -, -, -, -, -, -, hro⟩, hu⟩
    · exact (h.targets t ht).states x hx hu
    · exact nonHist ht (Or.inr (c.isDescendant_iff.2 ha))
    · exact hro.states x hx hu
  · rcases h.source x hx hxi with ⟨t, ht, hu⟩ | ⟨t, ht, ha⟩ |
      ⟨ch, ⟨a, hpa, -, -, hai, ⟨t0, ht0, ha0⟩, -, hro⟩, hu⟩
    · rcases hu with rfl | hu
      · have hpa : p ∈ c.ancestors x := by
          rw [c.ancestors_of_parent hp (c.parent_lt hwf hp)]; simp
        exact (c.parent_inside hxi hp).imp_left (ancIn ht hpa)
      · exact Or.inl ((h.targets t ht).parent x hx hu p hp)
    · have hpa : p ∈ c.ancestors t := c.ancestors_subset ha p (by
        rw [c.ancestors_of_parent hp (c.parent_lt hwf hp)]; simp)
      exact (c.parent_inside hxi hp).imp_left (ancIn ht hpa)
    · rcases hu with rfl | hu
      · rw [hpa] at hp
        cases hp
        exact Or.inl (ancIn ht0 ha0 hai)
      · exact Or.inl (hro.parent x hx hu p hp)
  · rcases h.source x hx hxi with ⟨t, ht, hu⟩ | ⟨t, ht, ha⟩ |
      ⟨ch, ⟨-, -, -, -, -, -, -, hro⟩, hu⟩
    · exact (h.targets t ht).compound x hx hu hc
    · obtain ⟨ch0, hch0, hu0⟩ := c.exists_child_toward (c.isDescendant_iff.2 ha)
      have hch0i : c.inside ch0 B = true := c.inside_trans (c.isDescendant_of_parent hwf hch0) hxi
      have hnp : c.isParallel x = false := by
        rcases c.kind_cases x with ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩ |
          ⟨-, -, -, h1⟩ <;>
          simp_all
      refine ⟨ch0, (c.mem_childStates_iff hwf).2 ⟨hch0, (nonHist ht hu0).2⟩,
        aboveIn ht hu0 hch0i, fun z hz hzE => ?_⟩
      obtain ⟨hzp, -⟩ := (c.mem_childStates_iff hwf).1 hz
      have hzi : c.inside z B = true := c.inside_trans (c.isDescendant_of_parent hwf hzp) hxi
      -- `z` too lies above a target.
      obtain ⟨t1, ht1, hu1⟩ : ∃ t1 ∈ T, c.Under t1 z := by
        rcases h.source z hzE hzi with ⟨t', ht', hu'⟩ | ⟨t', ht', ha'⟩ |
          ⟨ch', hr, hu'⟩
        · rcases hu' with rfl | hu'
          · exact ⟨z, ht', Under.refl c z⟩
          · exact absurd (ctx.anc_not_under c ht ht' ha (c.parent_under hu' hzp)) id
        · exact ⟨t', ht', Or.inr (c.isDescendant_iff.2 ha')⟩
        · obtain ⟨a', hpa', hpar', -⟩ := id hr
          rcases hu' with rfl | hu'
          · rw [hzp] at hpa'
            cases hpa'
            simp [hpar'] at hnp
          · exact absurd (hr.anc c ht ha (c.parent_under hu' hzp)) id
      by_cases hzc : z = ch0
      · exact hzc
      · by_cases e : t1 = t
        · subst e
          exact c.child_unique hwf hzp hch0 hu1 hu0
        · exact absurd (ctx.compat t1 ht1 t ht e)
            (c.not_apart_of_children hwf hnp hzp hch0 hzc hu1 hu0)
    · exact hro.compound x hx hu hc
  · rcases h.source x hx hxi with ⟨t, ht, hu⟩ | ⟨t, ht, ha⟩ |
      ⟨ch, ⟨-, -, -, -, -, -, -, hro⟩, hu⟩
    · exact (h.targets t ht).parallel x hx hu hpar
    · intro ch hch
      have hchi : c.inside ch B = true :=
        c.inside_trans (c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hch).1) hxi
      rcases (hM t ht x ha hxi).2 hpar ch hch with h1 | ⟨t', ht', hu'⟩
      · exact h1
      · exact aboveIn ht' hu' hchi
    · exact hro.parallel x hx hu hpar
  · -- Exactly one child of `B`.
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ ctx.ne
    have hti := (ctx.tgt t ht).2.2
    obtain ⟨w, hwd, hwu⟩ : ∃ w, c.domChild B w ∧ c.Under t w := by
      cases B with
      | root =>
        obtain ⟨tt, htt, -, hu⟩ := c.exists_top hwf t (ctx.tgt t ht).1
        exact ⟨tt, htt, hu⟩
      | state b =>
        obtain ⟨ch, hch, hu⟩ := c.exists_child_toward hti
        exact ⟨ch, hch, hu⟩
    have hwi : c.inside w B = true := by
      cases B with
      | root => rfl
      | state b => exact c.isDescendant_of_parent hwf hwd
    refine ⟨w, aboveIn ht hwu hwi, hwi, hwd, fun y hy hyi hyd => ?_⟩
    obtain ⟨t1, ht1, hu1⟩ : ∃ t1 ∈ T, c.Under t1 y := by
      have notBelow : ∀ {z}, c.isDescendant y z = true → c.inside z B = true → False := by
        intro z hyz hzi
        cases B with
        | root => simp [c.not_desc_of_top (show c.parent y = none from hyd)] at hyz
        | state b =>
          have := (c.parent_under hyz hyd).le
          have := c.lt_of_isDescendant hzi
          omega
      rcases h.source y hy hyi with ⟨t', ht', hu'⟩ | ⟨t', ht', ha'⟩ |
        ⟨ch', ⟨a', hpa', -, -, hai', -, -, -⟩, hu'⟩
      · rcases hu' with rfl | hu'
        · exact ⟨y, ht', Under.refl c y⟩
        · exact absurd (notBelow hu' (ctx.tgt t' ht').2.2) id
      · exact ⟨t', ht', Or.inr (c.isDescendant_iff.2 ha')⟩
      · rcases hu' with rfl | hu'
        · exfalso
          cases B with
          | root => simp [show c.parent y = none from hyd] at hpa'
          | state b =>
            rw [show c.parent y = some b from hyd] at hpa'
            cases hpa'
            simp [inside, c.not_desc_self] at hai'
        · exact absurd (notBelow hu' (c.inside_trans (c.isDescendant_of_parent hwf hpa') hai')) id
    by_cases hyw : y = w
    · exact hyw
    · by_cases e : t1 = t
      · subst e
        cases B with
        | root => exact c.top_unique hyd hwd hu1 hwu
        | state b => exact c.child_unique hwf hyd hwd hu1 hwu
      · refine absurd (ctx.compat t1 ht1 t ht e) ?_
        rcases ctx.kind with rfl | ⟨b, rfl, hb⟩
        · exact c.not_apart_of_tops hwf hyd hwd hyw hu1 hwu
        · have hnp : c.isParallel b = false := by
            rcases c.kind_cases b with ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩ |
              ⟨-, -, -, h1⟩ <;>
              simp_all
          exact c.not_apart_of_children hwf hnp hyd hwd hyw hu1 hwu

/-! ## The induction on fuel -/

/-- The entry of a list at `g + 1`, from the descents at `g + 1` and the
regions' descents at `g`. -/
theorem listSpec_of (hwf : c.WF) {r : Record} {dom : Dom} {g : Nat}
    (hD1 : c.DescSpec r dom (g + 1)) (hD0 : c.DescSpec r dom g) : c.ListSpec r dom (g + 1) := by
  intro B T e ctx hB hfuel
  have hdom : ∀ t ∈ T, c.inside t dom = true := fun t ht => by
    rcases hB with rfl | ⟨b, rfl, hbd⟩
    · exact (ctx.tgt t ht).2.2
    · exact c.inside_trans (ctx.tgt t ht).2.2 hbd
  obtain ⟨k1, l1, r1⟩ := c.phase1 hwf hD1 ctx hdom fun t ht => by
    have := c.bnd_le (ctx.tgt t ht).2.2; omega
  have p2 : c.Phase2 B T e.states (T.foldl (fun e x => c.addDesc r dom (g + 1) x e) e).states :=
    ⟨k1, fun x hx => (l1 x hx).imp_right fun ⟨t, ht, hu⟩ => ctx.inside c ht hu, r1,
      fun x hx hxi => by
        rcases l1 x hx with hx' | h'
        · simp [ctx.fresh x hx'] at hxi
        · exact Or.inl h'⟩
  have key := foldl_pre (fun pre (e' : Entering) => c.Phase2 B T e.states e'.states ∧
      (∀ x ∈ (T.foldl (fun e x => c.addDesc r dom (g + 1) x e) e).states, x ∈ e'.states) ∧
      ∀ t ∈ pre, ∀ a ∈ c.ancestors t, c.inside a B = true → c.Done T e'.states a)
    (f := fun e x => c.addAnc r dom (g + 1) x B e) T [] _ ⟨p2, fun _ hx => hx, by simp⟩
    (fun pre t rest e' hs ⟨hp, hk, hd⟩ => by
      simp only [List.nil_append] at hs
      have ht : t ∈ T := by rw [hs]; simp
      obtain ⟨q1, q2, q3⟩ := hp.ancestorsPass c hwf hD0 ctx hB (by omega) ht
      refine ⟨q1, fun x hx => q2 x (hk x hx), fun t' ht' a ha hai => ?_⟩
      rcases List.mem_append.1 ht' with ht' | ht'
      · exact (hd t' ht' a ha hai).mono c q2
      · rw [List.mem_singleton.1 ht'] at ha
        exact q3 a ha hai)
  simp only [List.nil_append] at key
  obtain ⟨f1, f2, f3⟩ := key
  exact ⟨fun x hx => f2 x (k1 x hx), f1.within, f1.legal c hwf ctx f3⟩

/-- The descents at `f + 1`, from the entry of a list and the descents at
`f`. -/
theorem descSpec_step (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record}
    (hr : c.RecordGood r) {dom : Dom} (hnb : c.NestBelow r dom) {f : Nat} (hL : c.ListSpec r dom f)
    (hD : c.DescSpec r dom f) : c.DescSpec r dom (f + 1) := by
  intro s e hs hnh hsdom hfuel hfresh
  have notDesc : ∀ x ∈ e.states, c.isDescendant x s = false := fun x hx =>
    Bool.eq_false_iff.2 fun h => hfresh x hx (Or.inr h)
  have hsE : s ∉ e.states := fun h => hfresh s h (Under.refl c s)
  rw [addDesc]
  simp only [hnh, Bool.false_eq_true, ite_false]
  rcases c.kind_cases s with ⟨hat, hnc, hnp, -⟩ | ⟨hc, -, hnp, -⟩ | ⟨hp, -, hnc, -⟩ |
    ⟨hh, -⟩
  · -- An atomic state.
    simp only [hnc, hnp, Bool.false_eq_true, ite_false]
    refine ⟨fun x hx => mem_ins.2 (Or.inr hx), fun x hx => ?_, ⟨mem_ins.2 (Or.inl rfl),
      fun x _ hu => ?_, fun x _ hd => ?_, fun x _ hu hc => ?_, fun x _ hu hpx => ?_⟩⟩
    · rcases mem_ins.1 hx with rfl | hx
      · exact Or.inr (Under.refl c _)
      · exact Or.inl hx
    · rcases hu with rfl | hd
      · exact ⟨hs, hnh⟩
      · simp [c.not_desc_of_atomic hwf hat] at hd
    · simp [c.not_desc_of_atomic hwf hat] at hd
    · rcases hu with rfl | hd
      · simp [hnc] at hc
      · simp [c.not_desc_of_atomic hwf hat] at hd
    · rcases hu with rfl | hd
      · simp [hnp] at hpx
      · simp [c.not_desc_of_atomic hwf hat] at hd
  · -- A compound state: its initial list, entered below it.
    simp only [hc, ite_true]
    have hcall := Call.top c hwf (ts := (c.st s).initial) fun x hx =>
      c.targetList_lt (c.compound_initial hwf hs hc) hx
    have hpk := c.kindOk_of hwf hs
    unfold kindOk at hpk
    dsimp only at hpk
    rw [c.kind_of_isCompound hc] at hpk
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hpk
    have hini_ne : (c.st s).initial ≠ [] := by simpa using hpk.1.1.1.2
    have hini_desc : ∀ x ∈ (c.st s).initial, c.isDescendant x s = true := hpk.1.2
    obtain ⟨facts, -⟩ := c.eff_facts hwf hsep hr _ _ _ hcall
    have ctx : c.ListCtx (.state s) (c.effTargets r (c.st s).initial)
        (ins s e.states) := by
      refine ⟨Or.inr ⟨s, rfl, hc⟩, c.effTargetsAux_nodup r _ _ _,
        c.eff_ne_nil hwf hsep hr hcall hini_ne,
        c.eff_compat hwf hsep hr _ _ _ hcall
          (c.goodListR_of (c.compound_initial hwf hs hc) c.initialPair
            (c.initialPair_good hnb fun x hx q hq =>
              c.inside_of_under (c.parent_under (hini_desc x hx) hq) hsdom)
            (hsep.2.1 s hs).1),
        fun y hy => ?_, fun x hx => ?_⟩
      · obtain ⟨h1, h2, x, hx, ho⟩ := facts y hy
        refine ⟨h1, h2, ?_⟩
        rcases ho with ⟨-, rfl⟩ | ⟨-, p, hp, hyp⟩
        · exact hini_desc y hx
        · exact c.desc_of_desc_under hyp (c.parent_under (hini_desc x hx) hp)
      · rcases mem_ins.1 hx with rfl | hx
        · exact c.not_desc_self _
        · exact notDesc x hx
    obtain ⟨k, l, lb⟩ := hL (.state s) _ ⟨ins s e.states, ins s e.defaultEntry,
        union e.historyContent (c.effDefaults r (c.st s).initial), e.outOfFuel⟩ ctx
      (Or.inr ⟨s, rfl, hsdom⟩) (by simp only [bnd]; omega)
    have hsE' := k s (mem_ins.2 (Or.inl rfl))
    refine ⟨fun x hx => k x (mem_ins.2 (Or.inr hx)), fun x hx => ?_,
      ⟨hsE', fun x hx hu => ?_, fun x hx hd p hp => ?_, fun x hx hu hcx => ?_,
        fun x hx hu hpx => ?_⟩⟩
    · rcases l x hx with hx | hx
      · rcases mem_ins.1 hx with rfl | hx
        · exact Or.inr (Under.refl c _)
        · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
    · rcases hu with rfl | hd
      · exact ⟨hs, hnh⟩
      · exact lb.states x hx hd
    · rcases lb.parent x hx hd p hp with h1 | h1
      · exact h1
      · cases h1; exact hsE'
    · rcases hu with rfl | hd
      · obtain ⟨w, hw, hwi, hwd, hu⟩ := lb.one
        refine ⟨w, (c.mem_childStates_iff hwf).2 ⟨hwd, (lb.states w hw hwi).2⟩, hw,
          fun z hz hzE => hu z hzE ?_ ((c.mem_childStates_iff hwf).1 hz).1⟩
        exact c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hz).1
      · exact lb.compound x hx hd hcx
    · rcases hu with rfl | hd
      · simp [hnp] at hpx
      · exact lb.parallel x hx hd hpx
  · -- A parallel state: each region, entered by default.
    simp only [hnc, hp, Bool.false_eq_true, ite_false, ite_true]
    have hcsnd : (c.childStates s).Nodup := by
      have := c.treeOk_of hwf hs
      simp only [treeOk, Bool.and_eq_true] at this
      exact ((increasing_pairwise this.1.1.2).sublist List.filter_sublist).imp Nat.ne_of_lt
    have childOf : ∀ ch ∈ c.childStates s, c.parent ch = some s ∧ c.isHistory ch = false :=
      fun ch hch => (c.mem_childStates_iff hwf).1 hch
    have key := foldl_pre (fun pre (e' : Entering) =>
        (∀ x ∈ ins s e.states, x ∈ e'.states) ∧
        (∀ x ∈ e'.states, x ∈ ins s e.states ∨ ∃ ch ∈ pre, c.Under x ch) ∧
        ∀ ch ∈ pre, c.Rooted e'.states ch)
      (f := fun e ch => if e.states.any (fun x => c.isDescendant x ch) then e
        else c.addDesc r dom f ch e)
      (c.childStates s) [] { e with states := ins s e.states }
      ⟨fun _ hx => hx, fun _ hx => Or.inl hx, by simp⟩ (fun pre ch rest e' hsplit ⟨hk, hl, hro⟩ =>
          by
        simp only [List.nil_append] at hsplit
        have hch : ch ∈ c.childStates s := by rw [hsplit]; simp
        have hchpre : ch ∉ pre := by
          have := hcsnd
          rw [hsplit] at this
          exact fun hm => (List.nodup_append.1 this).2.2 ch hm ch (by simp) rfl
        have hpreS : ∀ c' ∈ pre, c' ∈ c.childStates s := fun c' h' => by rw [hsplit]; simp [h']
        obtain ⟨hchp, hchh⟩ := childOf ch hch
        have hchs : c.isDescendant ch s = true := c.isDescendant_of_parent hwf hchp
        -- Nothing entered so far lies at or below `ch`.
        have fresh : ∀ x ∈ e'.states, ¬c.Under x ch := by
          intro x hx hu
          rcases hl x hx with hx | ⟨c', hc', hxc⟩
          · rcases mem_ins.1 hx with rfl | hx
            · have := hu.le; have := c.lt_of_isDescendant hchs; omega
            · exact hfresh x hx (Under.trans c hu (Or.inr hchs))
          · have hne : ch ≠ c' := fun e1 => hchpre (e1 ▸ hc')
            exact (c.apart_children hwf hp hchp (childOf c' (hpreS c' hc')).1 hne).disjoint c hne
              hu hxc
        have noskip : ¬(e'.states.any fun x => c.isDescendant x ch) = true := fun h' => by
          obtain ⟨x, hx, hd⟩ := List.any_eq_true.1 h'
          exact fresh x hx (Or.inr hd)
        simp only [noskip, Bool.false_eq_true, ite_false]
        obtain ⟨k', l', r'⟩ := hD ch e' (c.lt_size_of_parent hchp) hchh
          (c.inside_trans hchs hsdom) (by have := c.lt_of_isDescendant hchs; omega) fresh
        refine ⟨fun x hx => k' x (hk x hx), fun x hx => ?_, fun c' hc' => ?_⟩
        · rcases l' x hx with hx | hx
          · exact (hl x hx).imp_right fun ⟨c', h1, h2⟩ => ⟨c', by simp [h1], h2⟩
          · exact Or.inr ⟨ch, by simp, hx⟩
        · rcases List.mem_append.1 hc' with hc' | hc'
          · refine (hro c' hc').congr c hwf fun x hu => ⟨k' x, fun hx => ?_⟩
            rcases l' x hx with hx | hx
            · exact hx
            · have hne : ch ≠ c' := fun e1 => hchpre (e1 ▸ hc')
              exact absurd ((c.apart_children hwf hp hchp (childOf c' (hpreS c' hc')).1
                hne).disjoint c hne hx hu) id
          · rw [List.mem_singleton.1 hc']; exact r')
    simp only [List.nil_append] at key
    obtain ⟨k, l, ro⟩ := key
    have hsE' := k s (mem_ins.2 (Or.inl rfl))
    -- A state at or below a proper descendant of `s` that was entered lies in a region.
    have inRegion : ∀ x, x ∈ (List.foldl (fun (e : Entering) ch =>
        if e.states.any (fun x => c.isDescendant x ch) then e else c.addDesc r dom f ch e)
        { e with states := ins s e.states } (c.childStates s)).states →
        c.isDescendant x s = true → ∃ ch ∈ c.childStates s, c.Under x ch := by
      intro x hx hd
      rcases l x hx with hx | h'
      · rcases mem_ins.1 hx with rfl | hx
        · simp [c.not_desc_self] at hd
        · simp [notDesc x hx] at hd
      · exact h'
    refine ⟨fun x hx => k x (mem_ins.2 (Or.inr hx)), fun x hx => ?_,
      ⟨hsE', fun x hx hu => ?_, fun x hx hd p hpx => ?_, fun x hx hu hcx => ?_,
        fun x hx hu hpx => ?_⟩⟩
    · rcases l x hx with hx | ⟨ch, hch, hu⟩
      · rcases mem_ins.1 hx with rfl | hx
        · exact Or.inr (Under.refl c _)
        · exact Or.inl hx
      · exact Or.inr (Under.trans c hu (Or.inr (c.isDescendant_of_parent hwf (childOf ch hch).1)))
    · rcases hu with rfl | hd
      · exact ⟨hs, hnh⟩
      · obtain ⟨ch, hch, hu⟩ := inRegion x hx hd
        exact (ro ch hch).states x hx hu
    · obtain ⟨ch, hch, hu⟩ := inRegion x hx hd
      rcases hu with rfl | hu
      · rw [(childOf x hch).1] at hpx
        cases hpx
        exact hsE'
      · exact (ro ch hch).parent x hx hu p hpx
    · rcases hu with rfl | hd
      · simp [hnc] at hcx
      · obtain ⟨ch, hch, hu⟩ := inRegion x hx hd
        exact (ro ch hch).compound x hx hu hcx
    · rcases hu with rfl | hd
      · exact fun ch hch => (ro ch hch).root
      · obtain ⟨ch, hch, hu⟩ := inRegion x hx hd
        exact (ro ch hch).parallel x hx hu hpx
  · simp [hh] at hnh

/-- **The entry procedures enter what is legal**, at every fuel. -/
theorem entry_spec (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record} (hr : c.RecordGood r)
    (dom : Dom) (hnb : c.NestBelow r dom) : ∀ f, c.DescSpec r dom f ∧ c.ListSpec r dom f
  | 0 => ⟨fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ _ _ h => absurd h (by omega)⟩
  | f + 1 => by
    obtain ⟨hD, hL⟩ := entry_spec hwf hsep hr dom hnb f
    have hD1 := c.descSpec_step hwf hsep hr hnb hL hD
    exact ⟨hD1, c.listSpec_of hwf hD1 hD⟩

end Chart
end ScxmlCore
