import ScxmlCore.Configuration
import ScxmlCore.Fuel

/-!
# A chart that sits inside another

`Chart.Embeds J c k n τ above` says that the first `n` states of the chart
`c` stand in the chart `J` at positions moved by `k`, with the same kinds,
children, initial lists and defaults, below the states `above`, and that the
transition `t` of `c` stands in `J` at position `τ t`. A part of a composed
chart sits in it so (`ScxmlCore.Compose`), and so does a state cut out of a
chart with everything below it (`ScxmlCore.Cut`).

What `J` does inside the part is then what `c` does:

- `Embeds.effTargets_eq` and `Embeds.domain_eq`: a transition of the part has
  the same effective targets and the same domain;
- `Embeds.entry_sees`: an entry below a state of the part is the entry `c`
  makes, and touches nothing outside the part;
- `Embeds.microstep_shadow`: a microstep of `J` that no transition carries
  across the boundary is, seen inside the part, one microstep of `c` or none.
-/

namespace ScxmlCore

/-- The default of a history state, moved by `k`. -/
def HistoryDefault.moved (k : Nat) : HistoryDefault → HistoryDefault
  | .written ts rs => .written (ts.map (· + k)) rs
  | .parentsDefault => .parentsDefault

namespace Chart

/-- More fuel keeps a chain of defaults that ends. -/
theorem defaultsAcyclic_mono (c : Chart) : ∀ {f F : Nat} {seen : List Nat} {h : Nat}, f ≤ F →
    c.defaultsAcyclic f seen h = true → c.defaultsAcyclic F seen h = true
  | 0, _, _, _, _, h => by cases h
  | _ + 1, 0, _, _, hf, _ => absurd hf (by omega)
  | f + 1, F + 1, seen, h, hf, hac => by
    unfold defaultsAcyclic at hac ⊢
    split at hac
    · simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hac ⊢
      exact fun x hx => (hac x hx).imp_right fun h =>
        ⟨h.1, defaultsAcyclic_mono c (by omega) h.2⟩
    · rfl

/-- The first `n` states of `c` stand in `J` at positions moved by `k`, below
the states `above` (nearest first), and the transitions of `c` at `τ`. The
transitions agree in all but their targets, which `Embeds.Keeps` compares. -/
structure Embeds (J c : Chart) (k n : Nat) (τ : Nat → Nat) (above : List Nat) : Prop where
  le : n ≤ c.size
  size : c.size ≤ J.size
  kind : ∀ s, s < n → J.kind (s + k) = c.kind s
  children : ∀ s, s < n → (J.st (s + k)).children = (c.st s).children.map (· + k)
  initial : ∀ s, s < n → (J.st (s + k)).initial = (c.st s).initial.map (· + k)
  default : ∀ s, s < n →
    (J.st (s + k)).historyDefault = (c.st s).historyDefault.map (HistoryDefault.moved k)
  transitions : ∀ s, s < n → (J.st (s + k)).transitions = (c.st s).transitions.map τ
  content : ∀ s, s < n → (J.st (s + k)).id = (c.st s).id ∧
    (J.st (s + k)).onEntry = (c.st s).onEntry ∧ (J.st (s + k)).onExit = (c.st s).onExit ∧
    (J.st (s + k)).initialRaises = (c.st s).initialRaises
  parent : ∀ s p, s < n → (J.parent (s + k) = some (p + k) ↔ c.parent s = some p)
  parent_lt : ∀ s p, s < n → c.parent s = some p → p < n
  ancestors : ∀ s, s < n → J.ancestors (s + k) = (c.ancestors s).map (· + k) ++ above
  above : ∀ a ∈ above, a < k
  child_lt : ∀ s, s < n → ∀ x ∈ (c.st s).children, x < n
  initial_lt : ∀ s, s < n → ∀ x ∈ (c.st s).initial, x < n
  default_lt : ∀ s, s < n → ∀ ts rs, (c.st s).historyDefault = some (.written ts rs) →
    ∀ x ∈ ts, x < n
  tr_lt : ∀ t, t < c.tsize → τ t < J.tsize
  source_lt : ∀ t, t < c.tsize → (c.tr t).source < n
  source : ∀ t, t < c.tsize → (J.tr (τ t)).source = (c.tr t).source + k
  label : ∀ t, t < c.tsize → (J.tr (τ t)).descriptors = (c.tr t).descriptors ∧
    (J.tr (τ t)).guard = (c.tr t).guard ∧ (J.tr (τ t)).raises = (c.tr t).raises
  inj : ∀ a b, a < c.tsize → b < c.tsize → τ a = τ b → a = b

namespace Embeds

variable {J c : Chart} {k n : Nat} {τ : Nat → Nat} {above : List Nat}

/-! ## The tree inside the part -/

theorem isHistory_eq (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) :
    J.isHistory (s + k) = c.isHistory s := by
  simp only [isHistory, P.kind s hs]

theorem isAtomic_eq (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) :
    J.isAtomic (s + k) = c.isAtomic s := by
  simp only [isAtomic, P.kind s hs]

theorem isCompound_eq (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) :
    J.isCompound (s + k) = c.isCompound s := by
  simp only [isCompound, P.kind s hs]

theorem isParallel_eq (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) :
    J.isParallel (s + k) = c.isParallel s := by
  simp only [isParallel, P.kind s hs]

theorem isFinal_eq (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) :
    J.isFinal (s + k) = c.isFinal s := by
  simp only [isFinal, P.kind s hs]

theorem isDescendant_eq (P : Embeds J c k n τ above) {x : Nat} (hx : x < n) (s : Nat) :
    J.isDescendant (x + k) (s + k) = c.isDescendant x s := by
  rw [Bool.eq_iff_iff, J.isDescendant_iff, c.isDescendant_iff, P.ancestors x hx]
  simp only [List.mem_append, List.mem_map, Nat.add_right_cancel_iff, exists_eq_right]
  refine or_iff_left fun h => ?_
  have := P.above _ h
  omega

theorem childStates_eq (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) :
    J.childStates (s + k) = (c.childStates s).map (· + k) := by
  simp only [childStates, P.children s hs, List.filter_map]
  congr 1
  exact List.filter_congr fun x hx => by
    simp only [Function.comp, P.isHistory_eq (P.child_lt s hs x hx)]

theorem lt_size (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) : s < c.size :=
  Nat.lt_of_lt_of_le hs P.le

/-- What lies below a state of the part is in the part. -/
theorem desc_lt (hc : c.WF) (P : Embeds J c k n τ above) {x s : Nat}
    (h : c.isDescendant x s = true) (hs : s < n) : x < n := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    obtain ⟨p, hp, hlt, hu⟩ := c.isDescendant_iff_parent.1 h
    have hmem := (c.parent_facts hc (c.lt_size_of_parent hp) hp).2.2
    rcases hu with rfl | hu
    · exact P.child_lt _ hs _ hmem
    · exact P.child_lt _ (ih p hlt hu) _ hmem

theorem of_below (hJ : J.WF) (P : Embeds J c k n τ above) {x s : Nat} (hs : s < n)
    (h : J.isDescendant x (s + k) = true) : ∃ y, y < n ∧ x = y + k := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    obtain ⟨p, hp, hlt, hu⟩ := J.isDescendant_iff_parent.1 h
    have hmem := (J.parent_facts hJ (J.lt_size_of_parent hp) hp).2.2
    obtain ⟨z, hz, rfl⟩ : ∃ z, z < n ∧ p = z + k := by
      rcases hu with rfl | hu
      · exact ⟨s, hs, rfl⟩
      · exact ih p hlt hu
    rw [P.children z hz] at hmem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hmem
    exact ⟨y, P.child_lt z hz y hy, rfl⟩

/-! ## The checks of `WF` inside the part -/

theorem increasing_moved : ∀ l : List Nat, increasing (l.map (· + k)) = increasing l
  | [] => rfl
  | [_] => by simp [increasing]
  | a :: b :: l => by
    have := increasing_moved (b :: l)
    simp only [List.map_cons] at this ⊢
    simp only [increasing, this]
    congr 1
    simp

theorem any_moved {f g : Nat → Bool} {l : List Nat} (h : ∀ x ∈ l, f (x + k) = g x) :
    (l.map (· + k)).any f = l.any g := by
  rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, by rw [← h x hx]; exact e⟩,
    fun ⟨x, hx, e⟩ => ⟨x, hx, (h x hx).trans e⟩⟩

theorem all_moved {f g : Nat → Bool} {l : List Nat} (h : ∀ x ∈ l, f (x + k) = g x) :
    (l.map (· + k)).all f = l.all g := by
  rw [Bool.eq_iff_iff, List.all_map, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun x hx => by rw [Function.comp, h x hx]

theorem contains_moved (x : Nat) (l : List Nat) :
    (l.map (· + k)).contains (x + k) = l.contains x := by
  rw [Bool.eq_iff_iff]
  simp

theorem find?_moved {f g : Nat → Bool} : ∀ {l : List Nat}, (∀ x ∈ l, f (x + k) = g x) →
    (l.map (· + k)).find? f = (l.find? g).map (· + k)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, h x (by simp),
      find?_moved fun y hy => h y (by simp [hy])]
    split <;> rfl

/-- Two states of the part without a common ancestor in it are one, or one
below the other, or stand below a state that is not parallel. -/
def Rooted (_ : Embeds J c k n τ above) : Prop :=
  ∀ a b, a < n → b < n → c.nearestCommon a b = none →
    a = b ∨ c.isDescendant a b = true ∨ c.isDescendant b a = true ∨
      ∃ q rest, above = q :: rest ∧ J.isParallel q = false

theorem specPair_eq (P : Embeds J c k n τ above) (hroot : P.Rooted) {a b : Nat} (ha : a < n)
    (hb : b < n) : J.specPair (a + k) (b + k) = c.specPair a b := by
  have hne : (a + k != b + k) = (a != b) := by
    rw [Bool.eq_iff_iff]
    simp
  have hf := find?_moved (k := k) (l := c.ancestors a) (f := fun x => J.isDescendant (b + k) x)
    (g := fun x => c.isDescendant b x) fun x _ => P.isDescendant_eq hb x
  simp only [specPair, P.isDescendant_eq ha, P.isDescendant_eq hb, P.isHistory_eq ha,
    P.isHistory_eq hb, hne]
  cases h : c.nearestCommon a b with
  | some x =>
    have : J.commonParallel (a + k) (b + k) = c.commonParallel a b := by
      have hx := c.lt_of_mem_ancestors (List.mem_of_find?_eq_some h)
      simp only [commonParallel, h]
      simp only [nearestCommon] at h ⊢
      rw [P.ancestors a ha, List.find?_append, hf, h]
      exact P.isParallel_eq (Nat.lt_trans hx ha)
    rw [this]
  | none =>
    rcases hroot a b ha hb h with rfl | hd | hd | ⟨q, rest, rfl, hq⟩
    · simp
    · simp [hd]
    · simp [hd]
    · have : J.commonParallel (a + k) (b + k) = c.commonParallel a b := by
        simp only [commonParallel, h]
        simp only [nearestCommon] at h ⊢
        have hd : J.isDescendant (b + k) q = true := by
          rw [J.isDescendant_iff, P.ancestors b hb]
          simp
        rw [P.ancestors a ha, List.find?_append, hf, h]
        simp [hd, hq]
      rw [this]

theorem targetList_eq (P : Embeds J c k n τ above) (hroot : P.Rooted) (hJn : n + k ≤ J.size)
    {l : List Nat} (hl : ∀ x ∈ l, x < n) : J.targetList (l.map (· + k)) = c.targetList l := by
  have hspec : ∀ l : List Nat, (∀ x ∈ l, x < n) → J.spec (l.map (· + k)) = c.spec l := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro hl
      rw [List.map_cons, spec, spec, ih fun x hx => hl x (by simp [hx]),
        all_moved fun x hx => P.specPair_eq hroot (hl a (by simp)) (hl x (by simp [hx]))]
  have h1 : (l.map (· + k)).all (fun s => decide (s < J.size)) =
      l.all (fun s => decide (s < c.size)) := all_moved fun x hx => by
    have h1 := hl x hx
    have h2 := P.lt_size h1
    simp only [h2, decide_true, decide_eq_true_eq]
    omega
  simp only [targetList, h1, increasing_moved, hspec l hl]

theorem defaultsAcyclic_eq (P : Embeds J c k n τ above) : ∀ (f : Nat) (seen : List Nat) (h : Nat),
    h < n → J.defaultsAcyclic f (seen.map (· + k)) (h + k) = c.defaultsAcyclic f seen h
  | 0, _, _, _ => rfl
  | f + 1, seen, h, hl => by
    unfold defaultsAcyclic
    rw [P.default h hl]
    cases hd : (c.st h).historyDefault with
    | none => rfl
    | some d =>
      cases d with
      | parentsDefault => rfl
      | written ts rs =>
        refine all_moved fun x hx => ?_
        have hxl := P.default_lt h hl ts rs hd x hx
        have hne : (x + k != h + k) = (x != h) := by
          rw [Bool.eq_iff_iff]
          simp
        have := P.defaultsAcyclic_eq f (h :: seen) x hxl
        rw [List.map_cons] at this
        rw [P.isHistory_eq hxl, hne, contains_moved, this]

/-- The rules of the kind of a state are those `c` checks, when a top-level
state of `c` is no history state, and, when final, stands below no parallel
state. -/
theorem kindOk_eq (P : Embeds J c k n τ above) (hroot : P.Rooted) (hJn : n + k ≤ J.size) {s : Nat}
    (hs : s < n) (htop : c.parent s = none → c.isHistory s = false ∧ (c.isFinal s = true →
      ∀ p, J.parent (s + k) = some p → J.isParallel p = false)) :
    J.kindOk (s + k) = c.kindOk s := by
  obtain ⟨-, e1, e2, e3⟩ := P.content s hs
  have e4 : (J.st (s + k)).kind = (c.st s).kind := P.kind s hs
  have e5 : (J.st (s + k)).parent = J.parent (s + k) := rfl
  have e6 : (c.st s).parent = c.parent s := rfl
  unfold kindOk
  dsimp only
  simp only [e1, e2, e3, e4, e5, e6, P.childStates_eq hs, P.children s hs, P.initial s hs,
    P.transitions s hs, P.default s hs, List.isEmpty_map, Option.isNone_map]
  split
  · rfl
  · rw [P.targetList_eq hroot hJn (P.initial_lt s hs),
      all_moved fun x hx => P.isDescendant_eq (P.initial_lt s hs x hx) s]
  · rfl
  · rename_i hk
    congr 1
    cases hp : c.parent s with
    | some p =>
      have := (P.parent s p hs).2 hp
      have hlt := P.parent_lt s p hs hp
      rw [this]
      simp only [P.isParallel_eq hlt]
    | none =>
      cases hJ : J.parent (s + k) with
      | none => rfl
      | some p => simp [(htop hp).2 (by simp [isFinal, Chart.kind, hk]) p hJ]
  · rename_i h hk
    congr 1
    cases hp : c.parent s with
    | none =>
      have := (htop hp).1
      simp [isHistory, Chart.kind, hk] at this
    | some p =>
      rw [(P.parent s p hs).2 hp]
      cases hd : (c.st s).historyDefault with
      | none => rfl
      | some d =>
        cases d with
        | parentsDefault => rfl
        | written ts rs =>
          have hlt := P.default_lt s hs ts rs hd
          simp only [Option.map_some, HistoryDefault.moved, List.isEmpty_map,
            P.targetList_eq hroot hJn hlt]
          congr 1
          refine all_moved fun x hx => ?_
          cases h with
          | shallow =>
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, P.parent x p (hlt x hx)]
          | deep => exact P.isDescendant_eq (hlt x hx) p

/-! ## What the part sees of a list -/

/-- `l'` is what the part sees of the list `l` of positions of `J`. -/
def View (_ : Embeds J c k n τ above) (l l' : List Nat) : Prop :=
  (∀ y ∈ l', y < n) ∧ ∀ y, y < n → (y + k ∈ l ↔ y ∈ l')

theorem View.ins {P : Embeds J c k n τ above} {l l' : List Nat} (h : P.View l l') {y : Nat}
    (hy : y < n) : P.View (ins (y + k) l) (ins y l') := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rcases mem_ins.1 hz with rfl | hz
    · exact hy
    · exact h.1 z hz
  · rw [mem_ins, mem_ins, h.2 z hz, Nat.add_right_cancel_iff]

theorem View.union {P : Embeds J c k n τ above} {l l' : List Nat} (h : P.View l l') {a : List Nat}
    (ha : ∀ y ∈ a, y < n) : P.View (union l (a.map (· + k))) (union l' a) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · exact (mem_union.1 hz).elim (h.1 z) (ha z)
  · rw [mem_union, mem_union, h.2 z hz]
    simp

/-- What the part sees of an entry. -/
structure Sees (P : Embeds J c k n τ above) (e e' : Entering) : Prop where
  states : P.View e.states e'.states
  defaultEntry : P.View e.defaultEntry e'.defaultEntry
  historyContent : P.View e.historyContent e'.historyContent

theorem Sees.nil {P : Embeds J c k n τ above} : P.Sees {} {} :=
  have : P.View [] [] := ⟨fun _ h => (nomatch h), fun _ _ => by simp⟩
  ⟨this, this, this⟩

/-- Two folds, over a list and over it moved, keep what one step keeps. -/
theorem fold_sees (P : Embeds J c k n τ above) {F G : Entering → Nat → Entering} :
    ∀ {l : List Nat}, (∀ e e', ∀ x ∈ l, P.Sees e e' → P.Sees (F e (x + k)) (G e' x)) →
    ∀ {e e'}, P.Sees e e' → P.Sees ((l.map (· + k)).foldl F e) (l.foldl G e')
  | [], _, _, _, h => h
  | x :: _, hF, e, e', h => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    exact P.fold_sees (fun e e' y hy => hF e e' y (by simp [hy])) (hF e e' x (by simp) h)

/-! ## The record and the effective targets -/

/-- What the part sees of a record: the record of its history states, whose
states lie below the parents. -/
structure Holds (_ : Embeds J c k n τ above) (r r' : Record) : Prop where
  get : ∀ h, h < n → r.get? (h + k) = (r'.get? h).map (List.map (· + k))
  below : c.RecordBelow r'

theorem Holds.restores {P : Embeds J c k n τ above} {r r' : Record} (h : P.Holds r r') {s : Nat}
    (hs : s < n) : r.restores (s + k) = (r'.restores s).map (List.map (· + k)) := by
  rw [restores_eq, restores_eq, h.get s hs]
  cases r'.get? s with
  | none => rfl
  | some v => cases v <;> rfl

theorem historyDefault_eq (hc : c.WF) (P : Embeds J c k n τ above) {h : Nat} (hl : h < n)
    (hh : c.isHistory h = true) :
    J.historyDefault (h + k) =
      ((c.historyDefault h).1.map (· + k), (c.historyDefault h).2) := by
  have hlc := P.lt_size hl
  obtain ⟨p, hp⟩ := c.hist_parent hc hlc hh
  have hpl : p < n := Nat.lt_trans (c.parent_lt hc hp) hl
  have hpar : J.parentsDefault (h + k) = (c.parentsDefault h).map (· + k) := by
    simp only [parentsDefault, (P.parent h p hl).2 hp, hp, P.isParallel_eq hpl,
      P.childStates_eq hpl,
      P.initial p hpl, any_moved fun x hx => P.isHistory_eq (P.initial_lt p hpl x hx)]
    split
    · rfl
    · split
      · rw [List.map_take]
      · rfl
  simp only [historyDefault, P.default h hl]
  cases (c.st h).historyDefault with
  | none => simp [hpar]
  | some d => cases d <;> simp [hpar, HistoryDefault.moved]

theorem foldl_addOrd_moved : ∀ (l acc : List Nat),
    (l.map (· + k)).foldl addOrd (acc.map (· + k)) = (l.foldl addOrd acc).map (· + k)
  | [], _ => rfl
  | x :: l, acc => by
    have : addOrd (acc.map (· + k)) (x + k) = (addOrd acc x).map (· + k) := by
      simp only [addOrd, List.contains_eq_mem, List.mem_map, Nat.add_right_cancel_iff,
        exists_eq_right]
      split <;> simp
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, this, foldl_addOrd_moved l]

theorem foldl_moved {F G : List Nat → Nat → List Nat} : ∀ {l : List Nat},
    (∀ acc, ∀ x ∈ l, F (acc.map (· + k)) (x + k) = (G acc x).map (· + k)) → ∀ acc : List Nat,
      (l.map (· + k)).foldl F (acc.map (· + k)) = (l.foldl G acc).map (· + k)
  | [], _, _ => rfl
  | x :: l, h, acc => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, h acc x (by simp),
      foldl_moved fun acc y hy => h acc y (by simp [hy])]

/-- The default of a history state of the part names states of the part. -/
theorem historyDefault_lt (hc : c.WF) (P : Embeds J c k n τ above) {h : Nat} (hl : h < n)
    (hh : c.isHistory h = true) : ∀ x ∈ (c.historyDefault h).1, x < n := by
  obtain ⟨p, hp⟩ := c.hist_parent hc (P.lt_size hl) hh
  exact fun x hx => P.desc_lt hc ((c.historyDefault_facts hc (P.lt_size hl) hh hp).2.1 x hx)
    (Nat.lt_trans (c.parent_lt hc hp) hl)

theorem effTargetsAux_eq (hc : c.WF) (P : Embeds J c k n τ above) {r r' : Record}
    (hr : P.Holds r r') : ∀ (f F : Nat) (seen ts : List Nat), f ≤ F → c.Call f seen ts →
      (∀ x ∈ ts, x < n) →
      J.effTargetsAux r F (seen.map (· + k)) (ts.map (· + k)) =
        (c.effTargetsAux r' f seen ts).map (· + k) ∧
      J.effDefaultsAux r F (seen.map (· + k)) (ts.map (· + k)) =
        (c.effDefaultsAux r' f seen ts).map (· + k)
  | 0, _, _, _, _, h, _ => by obtain ⟨f, hf⟩ := h.pos c hc; cases hf
  | f + 1, 0, _, _, hf, _, _ => absurd hf (by omega)
  | f + 1, F + 1, seen, ts, hf, h, hl => by
    rw [effTargetsAux, effTargetsAux, effDefaultsAux, effDefaultsAux]
    refine ⟨foldl_moved (fun acc x hx => ?_) [], foldl_moved (fun acc x hx => ?_) []⟩
    all_goals
      simp only [P.isHistory_eq (hl x hx), contains_moved, hr.restores (hl x hx)]
      split
      · rename_i hh
        split
        · rfl
        obtain ⟨ih1, ih2⟩ := P.effTargetsAux_eq hc hr f F (x :: seen) (c.historyDefault x).1
          (by omega) (h.next c hc hx hh) (P.historyDefault_lt hc (hl x hx) hh)
        rw [List.map_cons] at ih1 ih2
        cases r'.restores x with
        | none =>
          simp only [Option.map_none, P.historyDefault_eq hc (hl x hx) hh, ih1, ih2]
          first
            | exact foldl_addOrd_moved _ _
            | exact foldl_addOrd_moved (x :: _) _
        | some v => first | rfl | exact foldl_addOrd_moved _ _
      · first | rfl | exact foldl_addOrd_moved [x] acc

/-- **The effective targets of a list of the part are those `c` finds.** -/
theorem effTargets_eq (hc : c.WF) (P : Embeds J c k n τ above) {r r' : Record}
    (hr : P.Holds r r') {ts : List Nat} (hl : ∀ x ∈ ts, x < n) :
    J.effTargets r (ts.map (· + k)) = (c.effTargets r' ts).map (· + k) ∧
      J.effDefaults r (ts.map (· + k)) = (c.effDefaults r' ts).map (· + k) := by
  have hs := P.size
  exact P.effTargetsAux_eq hc hr c.histFuel J.histFuel [] ts
    (by unfold histFuel; omega) (Call.top c hc fun x hx => P.lt_size (hl x hx)) hl

theorem effTargets_lt (hc : c.WF) (P : Embeds J c k n τ above) {r : Record}
    (hr : c.RecordBelow r) {ts : List Nat} (hl : ∀ x ∈ ts, x < n) :
    ∀ y ∈ c.effTargets r ts, y < n := by
  intro y hy
  obtain ⟨x, hx, h⟩ := (c.mem_effTargets_iff hc fun x hx => P.lt_size (hl x hx)).1 hy
  by_cases hh : c.isHistory x = true
  · obtain ⟨p, hp⟩ := c.hist_parent hc (P.lt_size (hl x hx)) hh
    exact P.desc_lt hc (h.desc c hc hr (c.isDescendant_of_parent hc hp))
      (Nat.lt_trans (c.parent_lt hc hp) (hl x hx))
  · rw [h.of_state c (by simpa using hh)]
    exact hl x hx

end Embeds

/-! ## Where a transition stays -/

variable (c : Chart)

/-- The transition `t` stays below the compound state `z`: its source and
its targets lie below `z`, or its source is `z` itself and it is internal.
Then its domain is `z` or lies below it, whatever the record. -/
def StaysBelow (t : Transition) (z : Nat) : Prop :=
  c.isCompound z = true ∧ (∀ x ∈ t.targets, c.isDescendant x z = true) ∧
    (c.isDescendant t.source z = true ∨ (t.source = z ∧ t.type = .internal))

variable {c}

theorem effTargets_below (hc : c.WF) {r : Record} (hr : c.RecordBelow r) {ts : List Nat} {z : Nat}
    (hts : ∀ x ∈ ts, c.isDescendant x z = true) :
    ∀ y ∈ c.effTargets r ts, c.isDescendant y z = true := by
  intro y hy
  obtain ⟨x, hx, h⟩ := (c.mem_effTargets_iff hc
    fun x hx => c.lt_size_of_isDescendant (hts x hx)).1 hy
  exact h.desc c hc hr (hts x hx)

/-- The defaults a list of targets takes lie where its targets lie, when the
default of a history state there does. -/
theorem effDefaultsAux_mem (r : Record) {S : Nat → Prop} (hS : ∀ x, S x → c.isHistory x = true →
    ∀ y ∈ (c.historyDefault x).1, S y) : ∀ (f : Nat) (seen ts : List Nat), (∀ x ∈ ts, S x) →
      ∀ y ∈ c.effDefaultsAux r f seen ts, S y
  | 0, _, _, _, _, h => by simp [effDefaultsAux] at h
  | f + 1, seen, ts, hts, y, h => by
    rw [effDefaultsAux] at h
    refine foldl_inv (fun acc : List Nat => ∀ y ∈ acc, S y) (by simp)
      (fun acc x hx ha => ?_) y h
    split
    · rename_i hh
      split
      · exact ha
      split
      · exact ha
      · intro y hy
        rcases (mem_foldl_addOrd _ _).1 hy with hy | hy
        · exact ha y hy
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact hts _ hx
          · exact effDefaultsAux_mem r hS f _ _ (hS x (hts x hx) hh) y hy
    · exact ha

theorem effDefaultsAux_below (hc : c.WF) (r : Record) {z : Nat} (f : Nat) (seen ts : List Nat) :
    (∀ x ∈ ts, c.isDescendant x z = true) →
      ∀ y ∈ c.effDefaultsAux r f seen ts, c.isDescendant y z = true :=
  effDefaultsAux_mem r (S := fun x => c.isDescendant x z = true) (fun x hx hh w hw => by
    obtain ⟨p, hp, -, hu⟩ := c.isDescendant_iff_parent.1 hx
    exact c.desc_of_desc_under
      ((c.historyDefault_facts hc (c.lt_size_of_isHistory hh) hh hp).2.1 w hw) hu) f seen ts

theorem StaysBelow.domain (hc : c.WF) {t : Transition} {z : Nat} (h : c.StaysBelow t z)
    {r : Record} (hr : c.RecordBelow r) {d : Dom} (hd : c.domain r t = some d) :
    ∃ a, d = .state a ∧ c.Under a z := by
  obtain ⟨hz, hts, hsrc⟩ := h
  have hin := effTargets_below hc hr hts
  unfold Chart.domain at hd
  dsimp only at hd
  split at hd
  · cases hd
  split at hd
  · cases hd
    exact ⟨_, rfl, hsrc.elim Or.inr fun e => Or.inl e.1⟩
  · rename_i hno
    rcases hsrc with hs | ⟨rfl, hi⟩
    · simp only [findLCCA, Option.some.injEq] at hd
      have hpz : (fun a => c.isCompound a &&
          (c.effTargets r t.targets).all (fun s => c.isDescendant s a)) z = true := by
        simpa [hz] using hin
      split at hd
      · rename_i a hf
        subst hd
        refine ⟨a, rfl, ?_⟩
        have hle := find?_max (c.ancestors_pairwise _) hf z (c.isDescendant_iff.1 hs) hpz
        rcases c.under_comparable (Or.inr (c.isDescendant_iff.2 (List.mem_of_find?_eq_some hf)))
          (Or.inr hs) with h | h
        · exact h
        · have := h.le
          exact Or.inl (by omega)
      · rename_i hf
        exact absurd hpz (by simpa using List.find?_eq_none.1 hf z (c.isDescendant_iff.1 hs))
    · refine absurd ?_ hno
      simpa [hi, hz] using hin

/-- An entry `e'` that differs from `e` only at states of which `Z` holds. -/
def Adds (Z : Nat → Prop) (e e' : Entering) : Prop :=
  ∀ x, ¬Z x → (x ∈ e'.states ↔ x ∈ e.states) ∧ (x ∈ e'.defaultEntry ↔ x ∈ e.defaultEntry) ∧
    (x ∈ e'.historyContent ↔ x ∈ e.historyContent)

theorem Adds.trans {Z : Nat → Prop} {a b e : Entering} (h1 : Adds Z a b) (h2 : Adds Z b e) :
    Adds Z a e := fun x hx =>
  ⟨(h2 x hx).1.trans (h1 x hx).1, (h2 x hx).2.1.trans (h1 x hx).2.1,
    (h2 x hx).2.2.trans (h1 x hx).2.2⟩

theorem Adds.refl {Z : Nat → Prop} (e : Entering) : Adds Z e e :=
  fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem fold_adds {Z : Nat → Prop} {F : Entering → Nat → Entering} {l : List Nat}
    (h : ∀ e, ∀ x ∈ l, Adds Z e (F e x)) (e : Entering) : Adds Z e (l.foldl F e) :=
  foldl_inv (Adds Z e) (Adds.refl e) fun _ x hx he => he.trans (h _ x hx)

theorem mem_ins_not {Z : Nat → Prop} {s x : Nat} {l : List Nat} (hs : Z s) (hx : ¬Z x) :
    x ∈ ins s l ↔ x ∈ l := by
  rw [mem_ins]
  exact or_iff_right fun e => hx (e ▸ hs)

theorem adds_ins {Z : Nat → Prop} {s : Nat} (hs : Z s) (e : Entering) :
    Adds Z e { e with states := ins s e.states } :=
  fun _ hx => ⟨mem_ins_not hs hx, Iff.rfl, Iff.rfl⟩

/-- An entry adds states of `Z` alone, when `Z` holds with a state of
everything below it. -/
theorem entry_adds (hc : c.WF) {r : Record} (hr : c.RecordBelow r) {Z : Nat → Prop}
    (hZ : ∀ x y, c.isDescendant x y = true → Z y → Z x) (d : Dom) : ∀ f : Nat,
      (∀ s e, s < c.size → Z s → Adds Z e (c.addDesc r d f s e)) ∧
      ∀ s stop e, (∀ a ∈ c.ancestorsWithin s stop d, Z a) → Adds Z e (c.addAnc r d f s stop e)
  | 0 => ⟨fun _ e _ _ => Adds.refl e, fun _ _ e _ => Adds.refl e⟩
  | f + 1 => by
    obtain ⟨ihD, ihA⟩ := entry_adds hc hr hZ d f
    have regions : ∀ s (e : Entering), Z s → Adds Z e ((c.childStates s).foldl (fun e ch =>
        if e.states.any (fun x => c.isDescendant x ch) then e
        else c.addDesc r d f ch e) e) := fun s e hs => fold_adds (fun e ch hch => by
      have hp := ((c.mem_childStates_iff hc).1 hch).1
      split
      · exact Adds.refl e
      · exact ihD ch e (c.lt_size_of_parent hp)
          (hZ ch s (c.isDescendant_of_parent hc hp) hs)) e
    refine ⟨fun s e hl hs => ?_, fun s stop e h => ?_⟩
    · rw [addDesc]
      split
      · exact Adds.refl e
      dsimp only
      split
      · rename_i hcomp
        have hini := (c.compound_facts hc hl hcomp).2
        have below := effTargets_below hc hr hini
        have hdef := effDefaultsAux_below hc r c.histFuel [] _ hini
        refine Adds.trans (fun x hx => ⟨mem_ins_not hs hx, mem_ins_not hs hx, ?_⟩)
          ((fold_adds (fun e x hx => ihD x e (c.lt_size_of_isDescendant (below x hx))
            (hZ x s (below x hx) hs)) _).trans (fold_adds (fun e x hx => ihA x _ e
              fun a ha => ?_) _))
        · rw [mem_union]
          exact or_iff_left fun h => hx (hZ x s (hdef x h) hs)
        · have h1 := c.mem_ancestorsWithin_below (below x hx) ha
          have h2 := c.mem_ancestors_of_mem_ancestorsWithin ha
          rcases c.ancestors_comparable h2 (c.isDescendant_iff.1 (below x hx)) with rfl | h3 | h3
          · exact hs
          · have := c.lt_of_mem_ancestors h3
            omega
          · exact hZ a s (c.isDescendant_iff.2 h3) hs
      · split
        · exact (adds_ins hs e).trans (regions s _ hs)
        · exact adds_ins hs e
    · rw [addAnc]
      refine fold_adds (fun e a ha => ?_) e
      dsimp only
      have hs := h a ha
      split
      · exact (adds_ins hs e).trans (regions a _ hs)
      · exact adds_ins hs e

namespace Embeds

variable {J c : Chart} {k n : Nat} {τ : Nat → Nat} {above : List Nat}

theorem Sees.adds {P : Embeds J c k n τ above} {e1 e2 e' : Entering} (h : P.Sees e1 e')
    {Z : Nat → Prop} (ha : Adds Z e1 e2) (hZ : ∀ y, y < n → ¬Z (y + k)) : P.Sees e2 e' :=
  ⟨⟨h.states.1, fun y hy => (ha _ (hZ y hy)).1.trans (h.states.2 y hy)⟩,
    ⟨h.defaultEntry.1, fun y hy => (ha _ (hZ y hy)).2.1.trans (h.defaultEntry.2 y hy)⟩,
    ⟨h.historyContent.1, fun y hy => (ha _ (hZ y hy)).2.2.trans (h.historyContent.2 y hy)⟩⟩

theorem effDefaults_lt (hc : c.WF) (P : Embeds J c k n τ above) {r : Record} {ts : List Nat}
    (hl : ∀ x ∈ ts, x < n) : ∀ y ∈ c.effDefaults r ts, y < n :=
  effDefaultsAux_mem r (S := (· < n)) (fun _ hx hh => P.historyDefault_lt hc hx hh) _ _ _ hl

/-! ## Domains -/

/-- The part is all that lies below the compound state `q`. -/
def Region (_ : Embeds J c k n τ above) (q : Nat) : Prop :=
  (∃ rest, above = q :: rest) ∧ J.isCompound q = true ∧
    ∀ x, J.isDescendant x q = true → ∃ y, y < n ∧ x = y + k

/-- The domain `d` of the part as a domain of `J`: the root becomes `q`. -/
def dom (k q : Nat) : Dom → Dom
  | .root => .state q
  | .state d => .state (d + k)

/-- Whether `d` is a domain `dom` moves rightly: a state of the part, or the
root when `q` is the state the part lies below. -/
def Fits (P : Embeds J c k n τ above) (q : Nat) (d : Dom) : Prop :=
  (∃ a, a < n ∧ d = .state a) ∨ (d = .root ∧ P.Region q)

theorem inside_dom (P : Embeds J c k n τ above) {q : Nat} {d : Dom} (hd : P.Fits q d) {x : Nat}
    (hx : x < n) : J.inside (x + k) (dom k q d) = c.inside x d := by
  rcases hd with ⟨a, -, rfl⟩ | ⟨rfl, ⟨rest, hr⟩, -, -⟩
  · exact P.isDescendant_eq hx a
  · simp only [dom, inside]
    rw [J.isDescendant_iff, P.ancestors x hx, hr]
    simp

theorem of_inside_dom (hJ : J.WF) (P : Embeds J c k n τ above) {q : Nat} {d : Dom}
    (hd : P.Fits q d) {x : Nat} (h : J.inside x (dom k q d) = true) :
    ∃ y, y < n ∧ x = y + k := by
  rcases hd with ⟨a, ha, rfl⟩ | ⟨rfl, -, -, hr⟩
  · exact P.of_below hJ ha h
  · exact hr x h

/-- The transition `t` of `c` keeps to the part: the transition of `J` at
`τ t` has its targets and type, and it stays below a state of the part, or
the part is all that lies below `q`. -/
structure Keeps (P : Embeds J c k n τ above) (q t : Nat) : Prop where
  targets : (J.tr (τ t)).targets = (c.tr t).targets.map (· + k)
  type : (J.tr (τ t)).type = (c.tr t).type
  lt : ∀ x ∈ (c.tr t).targets, x < n
  stays : (c.tr t).targets = [] ∨ (∃ z, z < n ∧ c.StaysBelow (c.tr t) z) ∨ P.Region q

/-- **A transition that keeps to the part has the domain `c` finds.** -/
theorem domain_eq (hc : c.WF) (P : Embeds J c k n τ above) {r r' : Record} (hr : P.Holds r r')
    {q t : Nat} (ht : t < c.tsize) (hk : P.Keeps q t) :
    J.domain r (J.tr (τ t)) = (c.domain r' (c.tr t)).map (dom k q) ∧
      ∀ d, c.domain r' (c.tr t) = some d → P.Fits q d := by
  have hs := P.source_lt t ht
  have hlt := P.effTargets_lt hc hr.below hk.lt
  have hall : ((c.effTargets r' (c.tr t).targets).map (· + k)).all
      (fun x => J.isDescendant x ((c.tr t).source + k)) =
      (c.effTargets r' (c.tr t).targets).all (fun x => c.isDescendant x (c.tr t).source) :=
    all_moved fun x hx => P.isDescendant_eq (hlt x hx) _
  have hfit : ∀ d, c.domain r' (c.tr t) = some d → P.Fits q d := by
    intro d hd
    rcases hk.stays with h0 | ⟨z, hz, h⟩ | h
    · have : c.effTargets r' [] = [] := rfl
      simp [domain, h0, this] at hd
    · obtain ⟨a, rfl, ha⟩ := h.domain hc hr.below hd
      refine Or.inl ⟨a, ?_, rfl⟩
      rcases ha with rfl | ha
      · exact hz
      · exact P.desc_lt hc ha hz
    · cases d with
      | root => exact Or.inr ⟨rfl, h⟩
      | state a =>
        refine Or.inl ⟨a, ?_, rfl⟩
        rcases c.domain_above hd with rfl | ha
        · exact hs
        · exact Nat.lt_trans (c.lt_of_mem_ancestors ha) hs
  refine ⟨?_, hfit⟩
  simp only [domain] at hfit ⊢
  simp only [hk.targets, hk.type, P.source t ht, (P.effTargets_eq hc hr hk.lt).1,
    List.isEmpty_map, P.isCompound_eq hs, hall]
  split
  · rfl
  rename_i hne
  split
  · rfl
  rename_i hni
  simp only [hne, hni, ite_false, Bool.false_eq_true] at hfit
  have hf : (c.ancestors (c.tr t).source).find? ((fun a => J.isCompound a &&
      ((c.effTargets r' (c.tr t).targets).map (· + k)).all (fun x => J.isDescendant x a)) ∘
        (· + k)) =
      (c.ancestors (c.tr t).source).find? (fun a => c.isCompound a &&
        (c.effTargets r' (c.tr t).targets).all (fun x => c.isDescendant x a)) := by
    have : ∀ l : List Nat, (∀ a ∈ l, a < n) → l.find? ((fun a => J.isCompound a &&
        ((c.effTargets r' (c.tr t).targets).map (· + k)).all (fun x => J.isDescendant x a)) ∘
          (· + k)) = l.find? (fun a => c.isCompound a &&
        (c.effTargets r' (c.tr t).targets).all (fun x => c.isDescendant x a)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.find?_cons, List.find?_cons, ih fun b hb => hl b (by simp [hb])]
        have hx := all_moved (f := fun x => J.isDescendant x (a + k))
          (g := fun x => c.isDescendant x a) fun x hx => P.isDescendant_eq (hlt x hx) a
        simp only [Function.comp, P.isCompound_eq (hl a (by simp)), hx]
    exact this _ fun a ha => Nat.lt_trans (c.lt_of_mem_ancestors ha) hs
  simp only [findLCCA] at hfit ⊢
  simp only [P.ancestors _ hs, List.find?_append, List.find?_map, hf]
  cases h : (c.ancestors (c.tr t).source).find? (fun a => c.isCompound a &&
      (c.effTargets r' (c.tr t).targets).all (fun x => c.isDescendant x a)) with
  | some a => simp [dom]
  | none =>
    simp only [h, Option.some.injEq, forall_eq'] at hfit
    rcases hfit with ⟨a, -, e⟩ | ⟨-, ⟨rest, rfl⟩, hq, -⟩
    · cases e
    · have : ((c.effTargets r' (c.tr t).targets).map (· + k)).all
          (fun x => J.isDescendant x q) = true := by
        rw [List.all_eq_true]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [J.isDescendant_iff, P.ancestors y (hlt y hy)]
        simp
      simp [hq, this, dom, -List.all_map]

/-! ## The entry -/

theorem any_below (hJ : J.WF) (P : Embeds J c k n τ above) {l l' : List Nat} (h : P.View l l')
    {s : Nat} (hs : s < n) :
    l.any (fun x => J.isDescendant x (s + k)) = l'.any (fun x => c.isDescendant x s) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hd⟩
    obtain ⟨y, hy, rfl⟩ := P.of_below hJ hs hd
    exact ⟨y, (h.2 y hy).1 hx, by rwa [P.isDescendant_eq hy] at hd⟩
  · rintro ⟨y, hy, hd⟩
    exact ⟨_, (h.2 y (h.1 y hy)).2 hy, by rwa [P.isDescendant_eq (h.1 y hy)]⟩

theorem takeWhile_moved {f g : Nat → Bool} : ∀ {l : List Nat},
    (∀ x ∈ l, f (x + k) = g x) → (l.map (· + k)).takeWhile f = (l.takeWhile g).map (· + k)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons, h x (by simp),
      takeWhile_moved fun y hy => h y (by simp [hy])]
    split <;> rfl

theorem takeWhile_append_stop {f : Nat → Bool} {a : Nat} (ha : f a = false) (b : List Nat) :
    ∀ l : List Nat, (l ++ a :: b).takeWhile f = l.takeWhile f
  | [] => by simp [ha]
  | x :: l => by
    rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons, takeWhile_append_stop ha b l]

theorem takeWhile_append_mem {f : Nat → Bool} (b : List Nat) : ∀ {l : List Nat},
    (∃ a ∈ l, f a = false) → (l ++ b).takeWhile f = l.takeWhile f
  | [], h => by simp at h
  | x :: l, h => by
    rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons]
    split
    · rename_i hx
      rw [takeWhile_append_mem b]
      obtain ⟨a, ha, hf⟩ := h
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hx] at hf; cases hf
      · exact ⟨a, ha, hf⟩
    · rfl

/-- The ancestors an entry adds up to a domain are those the part's entry
adds. -/
theorem ancestorsWithin_eq (P : Embeds J c k n τ above) {q s : Nat} (hs : s < n)
    {stop d D : Dom} (hstop : P.Fits q stop) (h : c.inside s stop = true)
    (hD : ∀ x, x < n → J.inside (x + k) D = c.inside x d) :
    J.ancestorsWithin (s + k) (dom k q stop) D = (c.ancestorsWithin s stop d).map (· + k) := by
  have hp : J.properAncestors (s + k) (dom k q stop) =
      (c.properAncestors s stop).map (· + k) := by
    rcases hstop with ⟨t, ht, rfl⟩ | ⟨rfl, ⟨rest, hr⟩, -, -⟩
    · have h1 : (t + k == s + k) = (t == s) := by
        rw [Bool.eq_iff_iff]
        simp
      simp only [dom, properAncestors, h1, P.isDescendant_eq ht, P.ancestors s hs]
      split
      · rfl
      · rw [takeWhile_append_mem _ ⟨t + k, List.mem_map.2 ⟨t, c.isDescendant_iff.1 h, rfl⟩,
          by simp⟩]
        exact takeWhile_moved fun x _ => by
          rw [Bool.eq_iff_iff]
          simp
    · have hqk : q < k := P.above q (by simp [hr])
      have hd : J.isDescendant (s + k) q = true := by
        rw [J.isDescendant_iff, P.ancestors s hs, hr]
        simp
      have hq : (q == s + k || J.isDescendant q (s + k)) = false := by
        simp only [J.not_desc_of_under (Or.inr hd), Bool.or_false, beq_eq_false_iff_ne]
        omega
      simp only [dom, properAncestors, hq, Bool.false_eq_true, ite_false, P.ancestors s hs, hr]
      rw [takeWhile_append_stop (by simp)]
      refine takeWhile_of_all fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simp only [bne_iff_ne]
      omega
  simp only [ancestorsWithin, hp]
  refine takeWhile_moved fun x hx => hD x ?_
  refine Nat.lt_trans (c.lt_of_mem_ancestors (c.mem_ancestors_of_mem_ancestorsWithin
    (dom := .root) (stop := stop) ?_)) hs
  rwa [ancestorsWithin, takeWhile_of_all (p := fun a => c.inside a .root) fun _ _ => rfl]

/-- **An entry of the part is the entry `c` makes.** -/
theorem entry_sees (hJ : J.WF) (hc : c.WF) (P : Embeds J c k n τ above) {r r' : Record}
    (hr : P.Holds r r') {d D : Dom} (hD : ∀ x, x < n → J.inside (x + k) D = c.inside x d) :
    ∀ f F : Nat, f ≤ F →
      (∀ s e e', s < n → 2 * (c.size - s) < f → P.Sees e e' →
        P.Sees (J.addDesc r D F (s + k) e) (c.addDesc r' d f s e')) ∧
      ∀ s stop S e e', s < n → J.ancestorsWithin (s + k) S D =
          (c.ancestorsWithin s stop d).map (· + k) → 0 < f →
        (∀ a ∈ c.ancestorsWithin s stop d, ∀ ch ∈ c.childStates a,
          2 * (c.size - ch) + 1 < f) → P.Sees e e' →
        P.Sees (J.addAnc r D F (s + k) S e) (c.addAnc r' d f s stop e')
  | 0, _, _ => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ h => absurd h (Nat.lt_irrefl _)⟩
  | f + 1, 0, h => absurd h (by omega)
  | f + 1, F + 1, hfF => by
    obtain ⟨ihD, ihA⟩ := entry_sees hJ hc P hr hD f F (by omega)
    have child : ∀ {s ch}, s < n → ch ∈ c.childStates s → s < ch ∧ ch < n := fun hs hch =>
      ⟨c.parent_lt hc ((c.mem_childStates_iff hc).1 hch).1,
        P.child_lt _ hs _ (c.mem_children_of_mem_childStates hch)⟩
    have regions : ∀ s (e e' : Entering), s < n →
        (∀ ch ∈ c.childStates s, 2 * (c.size - ch) < f) → P.Sees e e' →
        P.Sees ((J.childStates (s + k)).foldl (fun e ch =>
            if e.states.any (fun x => J.isDescendant x ch) then e
            else J.addDesc r D F ch e) e)
          ((c.childStates s).foldl (fun e ch =>
            if e.states.any (fun x => c.isDescendant x ch) then e
            else c.addDesc r' d f ch e) e') := fun s e e' hs h he => by
      rw [P.childStates_eq hs]
      refine P.fold_sees (fun e e' ch hch he => ?_) he
      rw [P.any_below hJ he.states (child hs hch).2]
      split
      · exact he
      · exact ihD ch e e' (child hs hch).2 (h ch hch) he
    refine ⟨fun s e e' hs hf he => ?_, fun s stop S e e' hs hS _ h he => ?_⟩
    · have hsc := P.lt_size hs
      rw [addDesc, addDesc, P.isHistory_eq hs]
      split
      · exact he
      dsimp only
      rw [P.isCompound_eq hs]
      split
      · rename_i hcomp
        have hini := (c.compound_facts hc hsc hcomp).2
        have hil := P.initial_lt s hs
        obtain ⟨h1, h2⟩ := P.effTargets_eq hc hr hil
        have below := effTargets_below hc hr.below hini
        have hdl := fun y hy => P.desc_lt hc
          (effDefaultsAux_below hc r' c.histFuel [] _ hini y hy) hs
        rw [P.initial s hs, h1, h2]
        refine P.fold_sees (fun e e' x hx he => ihA x (.state s) (.state (s + k)) e e'
          (P.desc_lt hc (below x hx) hs)
          (P.ancestorsWithin_eq (q := 0) (P.desc_lt hc (below x hx) hs) (Or.inl ⟨s, hs, rfl⟩)
            (below x hx) hD) (by omega)
          (fun a ha ch hch => by
            have := c.mem_ancestorsWithin_below (below x hx) ha
            have hac := c.lt_of_mem_ancestors (c.mem_ancestors_of_mem_ancestorsWithin ha)
            have := child (Nat.lt_trans hac (P.desc_lt hc (below x hx) hs)) hch
            have := P.lt_size this.2
            omega) he)
          (P.fold_sees (fun e e' x hx he => ihD x e e' (P.desc_lt hc (below x hx) hs) (by
            have := c.lt_of_isDescendant (below x hx)
            omega) he)
            ⟨he.states.ins hs, he.defaultEntry.ins hs, he.historyContent.union hdl⟩)
      · rw [P.isParallel_eq hs]
        have start : P.Sees { e with states := ins (s + k) e.states }
            { e' with states := ins s e'.states } :=
          ⟨he.states.ins hs, he.defaultEntry, he.historyContent⟩
        split
        · exact regions s _ _ hs (fun ch hch => by
            have := child hs hch
            omega) start
        · exact start
    · rw [addAnc, addAnc, hS]
      refine P.fold_sees (fun e e' a ha he => ?_) he
      have hal : a < n :=
        Nat.lt_trans (c.lt_of_mem_ancestors (c.mem_ancestors_of_mem_ancestorsWithin ha)) hs
      have start : P.Sees { e with states := ins (a + k) e.states }
          { e' with states := ins a e'.states } :=
        ⟨he.states.ins hal, he.defaultEntry, he.historyContent⟩
      dsimp only
      rw [P.isParallel_eq hal]
      split
      · exact regions a _ _ hal (fun ch hch => by
          have := h a ha ch hch
          omega) start
      · exact start

end Embeds

end Chart
end ScxmlCore
