import ScxmlCore.LegalGraph
import ScxmlCore.Project

/-!
# Two charts that differ only in where their states stand

`Chart.Renames c d φ τ` says that the chart `d` is the chart `c` with its
states moved by `φ` and its transitions by `τ`: the state at `φ s` of `d` has
the id, the kind, the content, the parent, the default entry and the
transitions of the state `s` of `c`, each named by its new position. Where
the order of two states decides what a run does, `φ` keeps it: the regions
of a parallel state, and two history states of one parent whose defaults both
raise events.

Such charts make the same runs, step by step, as long as `φ` and `τ` keep the
order inside each configuration the run goes through (`Chart.KeepsOrder`):
`Chart.Renames.runs`.
-/

namespace ScxmlCore

/-- The domain `d` with its state moved by `φ`. -/
def Dom.moved (φ : Nat → Nat) : Dom → Dom
  | .root => .root
  | .state s => .state (φ s)

/-- What a microstep did, its states moved by `φ` and its transitions by
`τ`. -/
def Micro.moved (φ τ : Nat → Nat) (m : Micro) : Micro :=
  { event := m.event, transitions := m.transitions.map τ, exited := m.exited.map φ,
    entered := m.entered.map φ }

namespace Chart

/-- The chart `d` is the chart `c` with its states moved by `φ` and its
transitions by `τ`. -/
structure Renames (c d : Chart) (φ τ : Nat → Nat) : Prop where
  inj : ∀ a b, φ a = φ b → a = b
  tinj : ∀ a b, τ a = τ b → a = b
  onto : ∀ x, ∃ y, φ y = x
  lt : ∀ s, φ s < d.size ↔ s < c.size
  size : d.size = c.size
  id : ∀ s, (d.st (φ s)).id = (c.st s).id
  kind : ∀ s, d.kind (φ s) = c.kind s
  parent : ∀ s, d.parent (φ s) = (c.parent s).map φ
  up : ∀ s p, c.parent s = some p → φ p < φ s
  children : ∀ s, ((d.st (φ s)).children).Perm ((c.st s).children.map φ)
  /-- The regions of a parallel state stand in the same order. -/
  regions : ∀ s, c.isParallel s = true → d.childStates (φ s) = (c.childStates s).map φ
  first : d.initial = c.initial.map φ
  initial : ∀ s, (d.st (φ s)).initial = (c.st s).initial.map φ
  default : ∀ h, c.isHistory h = true →
    (d.historyDefault (φ h)).1 = (c.historyDefault h).1.map φ
  content : ∀ h, (d.historyDefault (φ h)).2 = (c.historyDefault h).2
  /-- Two history states of one parent whose defaults both raise events stand
  in the same order. -/
  contentOrder : ∀ g h, g < h → c.parent g = c.parent h → (c.historyDefault g).2 ≠ [] →
    (c.historyDefault h).2 ≠ [] → φ g < φ h
  onEntry : ∀ s, (d.st (φ s)).onEntry = (c.st s).onEntry
  onExit : ∀ s, (d.st (φ s)).onExit = (c.st s).onExit
  initialRaises : ∀ s, (d.st (φ s)).initialRaises = (c.st s).initialRaises
  transitions : ∀ s, (d.st (φ s)).transitions = (c.st s).transitions.map τ
  source : ∀ s, ∀ t ∈ (c.st s).transitions, (d.tr (τ t)).source = φ (c.tr t).source
  descriptors : ∀ s, ∀ t ∈ (c.st s).transitions, (d.tr (τ t)).descriptors = (c.tr t).descriptors
  guard : ∀ s, ∀ t ∈ (c.st s).transitions, (d.tr (τ t)).guard = (c.tr t).guard
  targets : ∀ s, ∀ t ∈ (c.st s).transitions, (d.tr (τ t)).targets = (c.tr t).targets.map φ
  raises : ∀ s, ∀ t ∈ (c.st s).transitions, (d.tr (τ t)).raises = (c.tr t).raises
  /-- The type decides something only for a transition of a compound state. -/
  type : ∀ s, ∀ t ∈ (c.st s).transitions, c.isCompound (c.tr t).source = true →
    (d.tr (τ t)).type = (c.tr t).type

/-- `φ` keeps the order of the states of `cfg`, and `τ` that of the
transitions of these states and their ancestors that raise events. -/
structure KeepsOrder (c : Chart) (φ τ : Nat → Nat) (cfg : List Nat) : Prop where
  states : ∀ a ∈ cfg, ∀ b ∈ cfg, a < b → φ a < φ b
  rows : ∀ x ∈ cfg, ∀ y ∈ cfg, ∀ a ∈ x :: c.ancestors x, ∀ b ∈ y :: c.ancestors y,
    ∀ t ∈ (c.st a).transitions, ∀ u ∈ (c.st b).transitions, t < u →
      (c.tr t).raises ≠ [] → (c.tr u).raises ≠ [] → τ t < τ u

/-! ## Lists moved by an injection -/

section lists

variable {φ : Nat → Nat} (inj : ∀ a b, φ a = φ b → a = b)
include inj

theorem mem_map_inj {x : Nat} {l : List Nat} : φ x ∈ l.map φ ↔ x ∈ l := by
  rw [List.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => inj _ _ e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem contains_map (l : List Nat) (x : Nat) : (l.map φ).contains (φ x) = l.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact mem_map_inj inj

theorem addOrd_map (acc : List Nat) (x : Nat) :
    addOrd (acc.map φ) (φ x) = (addOrd acc x).map φ := by
  simp only [addOrd, contains_map inj]
  split <;> simp

theorem foldl_addOrd_map : ∀ (l acc : List Nat),
    (l.map φ).foldl addOrd (acc.map φ) = (l.foldl addOrd acc).map φ
  | [], _ => rfl
  | x :: l, acc => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, addOrd_map inj, foldl_addOrd_map l]

theorem erase_map (l : List Nat) (x : Nat) : (l.map φ).erase (φ x) = (l.erase x).map φ := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : y = x
    · simp [h]
    · have : φ y ≠ φ x := fun e => h (inj _ _ e)
      simp [h, this, ih]

end lists

theorem filter_map_eq {φ : Nat → Nat} {f g : Nat → Bool} {l : List Nat}
    (h : ∀ x ∈ l, f (φ x) = g x) : (l.map φ).filter f = (l.filter g).map φ := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun x hx => h x hx

theorem takeWhile_map_eq {φ : Nat → Nat} {f g : Nat → Bool} : ∀ {l : List Nat},
    (∀ x ∈ l, f (φ x) = g x) → (l.map φ).takeWhile f = (l.takeWhile g).map φ
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons, h x (by simp),
      takeWhile_map_eq fun y hy => h y (by simp [hy])]
    split <;> rfl

theorem foldl_map_eq {φ ψ : Nat → Nat} {F G : List Nat → Nat → List Nat} : ∀ {l : List Nat},
    (∀ acc, ∀ x ∈ l, F (acc.map ψ) (φ x) = (G acc x).map ψ) → ∀ acc : List Nat,
      (l.map φ).foldl F (acc.map ψ) = (l.foldl G acc).map ψ
  | [], _, _ => rfl
  | x :: l, h, acc => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, h acc x (by simp),
      foldl_map_eq fun acc y hy => h acc y (by simp [hy])]

theorem flatMap_congr {β : Type} {f g : Nat → List β} : ∀ {l : List Nat},
    (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      flatMap_congr fun y hy => h y (by simp [hy])]

/-- The set `l'` is the set `l` moved by `φ`. -/
def Image (φ : Nat → Nat) (l' l : List Nat) : Prop := ∀ x, x ∈ l' ↔ ∃ y ∈ l, φ y = x

theorem Image.of_map (φ : Nat → Nat) (l : List Nat) : Image φ (l.map φ) l :=
  fun _ => List.mem_map

theorem Image.mem {φ : Nat → Nat} {l' l : List Nat} (h : Image φ l' l)
    (inj : ∀ a b, φ a = φ b → a = b) {x : Nat} : φ x ∈ l' ↔ x ∈ l :=
  (h _).trans ⟨fun ⟨_, hy, e⟩ => inj _ _ e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem contains_image {φ : Nat → Nat} {l' l : List Nat} (h : Image φ l' l)
    (inj : ∀ a b, φ a = φ b → a = b) (x : Nat) : l'.contains (φ x) = l.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact h.mem inj

theorem Image.ins {φ : Nat → Nat} {l' l : List Nat} (h : Image φ l' l) (s : Nat) :
    Image φ (ins (φ s) l') (ins s l) := by
  intro x
  simp only [mem_ins, h x]
  constructor
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨s, .inl rfl, rfl⟩
    · exact ⟨y, .inr hy, rfl⟩
  · rintro ⟨y, rfl | hy, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨y, hy, rfl⟩

theorem Image.union {φ : Nat → Nat} {l' l a' a : List Nat} (h : Image φ l' l)
    (ha : Image φ a' a) : Image φ (union l' a') (union l a) := by
  intro x
  simp only [mem_union, h x, ha x]
  constructor
  · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
    · exact ⟨y, .inl hy, e⟩
    · exact ⟨y, .inr hy, e⟩
  · rintro ⟨y, hy | hy, e⟩
    · exact .inl ⟨y, hy, e⟩
    · exact .inr ⟨y, hy, e⟩

theorem Image.any {φ : Nat → Nat} {l' l : List Nat} (h : Image φ l' l) {f g : Nat → Bool}
    (hf : ∀ x ∈ l, f (φ x) = g x) : l'.any f = l.any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨y, hy, rfl⟩ := (h x).1 hx
    exact ⟨y, hy, hf y hy ▸ e⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨φ y, (h _).2 ⟨y, hy, rfl⟩, (hf y hy).trans e⟩

theorem Image.all {φ : Nat → Nat} {l' l : List Nat} (h : Image φ l' l) {f g : Nat → Bool}
    (hf : ∀ x ∈ l, f (φ x) = g x) : l'.all f = l.all g := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · exact fun h' y hy => hf y hy ▸ h' _ ((h _).2 ⟨y, hy, rfl⟩)
  · intro h' x hx
    obtain ⟨y, hy, rfl⟩ := (h x).1 hx
    exact (hf y hy).trans (h' y hy)

/-- A sorted set moved by an injection that keeps its order is the list
moved. -/
theorem Image.eq_map {φ : Nat → Nat} {l' l : List Nat} (h : Image φ l' l)
    (hs' : l'.Pairwise (· < ·)) (hs : l.Pairwise (· < ·))
    (hm : ∀ a ∈ l, ∀ b ∈ l, a < b → φ a < φ b) : l' = l.map φ := by
  refine sorted_ext hs' ?_ fun x => (h x).trans List.mem_map.symm
  rw [List.pairwise_map]
  exact hs.imp_of_mem fun ha hb hab => hm _ ha _ hb hab

/-! ## The tree -/

namespace Renames

variable {c d : Chart} {φ τ : Nat → Nat} (R : Renames c d φ τ)
include R

theorem isHistory_eq (s : Nat) : d.isHistory (φ s) = c.isHistory s := by
  simp only [isHistory, R.kind]

theorem isAtomic_eq (s : Nat) : d.isAtomic (φ s) = c.isAtomic s := by
  simp only [isAtomic, R.kind]

theorem isCompound_eq (s : Nat) : d.isCompound (φ s) = c.isCompound s := by
  simp only [isCompound, R.kind]

theorem isParallel_eq (s : Nat) : d.isParallel (φ s) = c.isParallel s := by
  simp only [isParallel, R.kind]

theorem isFinal_eq (s : Nat) : d.isFinal (φ s) = c.isFinal s := by
  simp only [isFinal, R.kind]

theorem ancestors_eq (hc : c.WF) (s : Nat) : d.ancestors (φ s) = (c.ancestors s).map φ := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    cases hp : c.parent s with
    | none =>
      rw [c.ancestors_of_not_parent (by simp [hp]),
        d.ancestors_of_not_parent (by simp [R.parent, hp])]
      rfl
    | some p =>
      have hlt := c.parent_lt hc hp
      rw [c.ancestors_of_parent hp hlt,
        d.ancestors_of_parent (p := φ p) (by simp [R.parent, hp]) (R.up s p hp), ih p hlt,
        List.map_cons]

theorem isDescendant_eq (hc : c.WF) (x s : Nat) :
    d.isDescendant (φ x) (φ s) = c.isDescendant x s := by
  rw [isDescendant, R.ancestors_eq hc, contains_map R.inj, isDescendant]

theorem childStates_image (s : Nat) : Image φ (d.childStates (φ s)) (c.childStates s) := by
  intro x
  simp only [childStates, List.mem_filter, (R.children s).mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨y, ⟨hy, by rwa [R.isHistory_eq] at h⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rwa [R.isHistory_eq]⟩

theorem inside_eq (hc : c.WF) (x : Nat) (D : Dom) :
    d.inside (φ x) (D.moved φ) = c.inside x D := by
  cases D with
  | root => rfl
  | state s => exact R.isDescendant_eq hc x s

/-! ## The record, the effective targets and the domain -/

omit R in
/-- The record `r'` is the record `r` moved by `φ`. -/
def Holds (φ : Nat → Nat) (r' r : Record) : Prop :=
  ∀ h, r'.get? (φ h) = (r.get? h).map (List.map φ)

omit R in
theorem Holds.restores {r' r : Record} (h : Holds φ r' r) (s : Nat) :
    r'.restores (φ s) = (r.restores s).map (List.map φ) := by
  rw [restores_eq, restores_eq, h s]
  cases r.get? s with
  | none => rfl
  | some v => cases v <;> rfl

theorem effTargetsAux_eq {r' r : Record} (hr : Holds φ r' r) : ∀ (f : Nat) (seen ts : List Nat),
    d.effTargetsAux r' f (seen.map φ) (ts.map φ) = (c.effTargetsAux r f seen ts).map φ ∧
      d.effDefaultsAux r' f (seen.map φ) (ts.map φ) = (c.effDefaultsAux r f seen ts).map φ
  | 0, _, _ => ⟨rfl, rfl⟩
  | f + 1, seen, ts => by
    refine ⟨foldl_map_eq (fun acc x _ => ?_) [], foldl_map_eq (fun acc x _ => ?_) []⟩
    all_goals
      simp only [R.isHistory_eq, contains_map R.inj, hr.restores]
      split
      · rename_i hh
        split
        · rfl
        obtain ⟨ih1, ih2⟩ := effTargetsAux_eq hr f (x :: seen) (c.historyDefault x).1
        rw [List.map_cons] at ih1 ih2
        cases r.restores x with
        | none =>
          simp only [Option.map_none, R.default x hh, ih1, ih2]
          first
            | exact foldl_addOrd_map R.inj _ _
            | exact foldl_addOrd_map R.inj (x :: _) _
        | some v => first | rfl | exact foldl_addOrd_map R.inj _ _
      · first | rfl | exact addOrd_map R.inj acc x

theorem effTargets_eq {r' r : Record} (hr : Holds φ r' r) (ts : List Nat) :
    d.effTargets r' (ts.map φ) = (c.effTargets r ts).map φ := by
  have := (R.effTargetsAux_eq hr c.histFuel [] ts).1
  simpa only [effTargets, histFuel, R.size, List.map_nil] using this

theorem effDefaults_eq {r' r : Record} (hr : Holds φ r' r) (ts : List Nat) :
    d.effDefaults r' (ts.map φ) = (c.effDefaults r ts).map φ := by
  have := (R.effTargetsAux_eq hr c.histFuel [] ts).2
  simpa only [effDefaults, histFuel, R.size, List.map_nil] using this

theorem domain_eq (hc : c.WF) {r' r : Record} (hr : Holds φ r' r) {s t : Nat}
    (ht : t ∈ (c.st s).transitions) :
    d.domain r' (d.tr (τ t)) = (c.domain r (c.tr t)).map (Dom.moved φ) := by
  have hall : ∀ a, ((c.effTargets r (c.tr t).targets).map φ).all
      (fun x => d.isDescendant x (φ a)) =
      (c.effTargets r (c.tr t).targets).all (fun x => c.isDescendant x a) := fun a =>
    (Image.of_map φ _).all fun x _ => R.isDescendant_eq hc x a
  have hty : ((d.tr (τ t)).type == .internal && c.isCompound (c.tr t).source) =
      ((c.tr t).type == .internal && c.isCompound (c.tr t).source) := by
    cases h : c.isCompound (c.tr t).source
    · simp
    · rw [R.type s t ht h]
  simp only [domain, R.targets s t ht, R.effTargets_eq hr, R.source s t ht, R.isCompound_eq,
    List.isEmpty_map, hall, hty]
  split
  · rfl
  split
  · rfl
  simp only [findLCCA, R.ancestors_eq hc, List.find?_map, Function.comp_def, R.isCompound_eq,
    hall]
  cases (c.ancestors (c.tr t).source).find? _ <;> rfl

theorem exitSet_image (hc : c.WF) {r' r : Record} (hr : Holds φ r' r) {cfg' cfg : List Nat}
    (hcfg : Image φ cfg' cfg) {ts : List Nat} (ht : ∀ t ∈ ts, ∃ s, t ∈ (c.st s).transitions) :
    Image φ (d.exitSet cfg' r' ((ts.map τ).map d.tr)) (c.exitSet cfg r (ts.map c.tr)) := by
  intro x
  simp only [mem_exitSet, List.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨t, hts, rfl⟩, rfl⟩, h1, D, h2, h3, h4⟩
    obtain ⟨s, hs⟩ := ht t hts
    rw [R.domain_eq hc hr hs] at h2
    obtain ⟨E, h5, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨y, hy, rfl⟩ := (hcfg x).1 h3
    refine ⟨y, ⟨_, ⟨t, hts, rfl⟩, ?_, E, h5, hy, by rwa [R.inside_eq hc] at h4⟩, rfl⟩
    rw [R.targets s t hs] at h1
    simpa using h1
  · rintro ⟨y, ⟨_, ⟨t, hts, rfl⟩, h1, D, h2, h3, h4⟩, rfl⟩
    obtain ⟨s, hs⟩ := ht t hts
    refine ⟨_, ⟨_, ⟨t, hts, rfl⟩, rfl⟩, ?_, D.moved φ, ?_, (hcfg _).2 ⟨y, h3, rfl⟩, ?_⟩
    · rw [R.targets s t hs]
      simpa using h1
    · rw [R.domain_eq hc hr hs, h2]
      rfl
    · rwa [R.inside_eq hc]

/-! ## The entry -/

omit R in
/-- The entry `e'` is the entry `e` moved by `φ`. -/
structure Sees (φ : Nat → Nat) (e' e : Entering) : Prop where
  states : Image φ e'.states e.states
  defaultEntry : Image φ e'.defaultEntry e.defaultEntry
  historyContent : Image φ e'.historyContent e.historyContent
  outOfFuel : e'.outOfFuel = e.outOfFuel

omit R in
theorem fold_sees {F G : Entering → Nat → Entering} : ∀ {l : List Nat},
    (∀ e' e, ∀ x ∈ l, Sees φ e' e → Sees φ (F e' (φ x)) (G e x)) →
      ∀ {e' e}, Sees φ e' e → Sees φ ((l.map φ).foldl F e') (l.foldl G e)
  | [], _, _, _, h => h
  | x :: _, hF, e', e, h => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    exact fold_sees (fun e' e y hy => hF e' e y (by simp [hy])) (hF e' e x (by simp) h)

theorem ancestorsWithin_eq (hc : c.WF) (s : Nat) (stop D : Dom) :
    d.ancestorsWithin (φ s) (stop.moved φ) (D.moved φ) = (c.ancestorsWithin s stop D).map φ := by
  have hp : d.properAncestors (φ s) (stop.moved φ) = (c.properAncestors s stop).map φ := by
    cases stop with
    | root => exact R.ancestors_eq hc s
    | state t =>
      have h : ∀ a b, (φ a == φ b) = (a == b) := fun a b => by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨R.inj a b, fun e => e ▸ rfl⟩
      simp only [Dom.moved, properAncestors, h, R.isDescendant_eq hc, R.ancestors_eq hc]
      split
      · rfl
      · exact takeWhile_map_eq fun x _ => by simp only [bne, h]
  rw [ancestorsWithin, ancestorsWithin, hp]
  exact takeWhile_map_eq fun x _ => R.inside_eq hc x D

/-- **An entry of `d` is the entry of `c`, moved.** -/
theorem entry_sees (hc : c.WF) {r' r : Record} (hr : Holds φ r' r) (D : Dom) : ∀ f : Nat,
    (∀ s e' e, Sees φ e' e →
      Sees φ (d.addDesc r' (D.moved φ) f (φ s) e') (c.addDesc r D f s e)) ∧
    ∀ s stop e' e, Sees φ e' e →
      Sees φ (d.addAnc r' (D.moved φ) f (φ s) (stop.moved φ) e') (c.addAnc r D f s stop e)
  | 0 => ⟨fun _ _ _ h => ⟨h.states, h.defaultEntry, h.historyContent, rfl⟩,
      fun _ _ _ _ h => ⟨h.states, h.defaultEntry, h.historyContent, rfl⟩⟩
  | f + 1 => by
    obtain ⟨ihD, ihA⟩ := entry_sees hc hr D f
    have regions : ∀ s e' e, c.isParallel s = true → Sees φ e' e →
        Sees φ ((d.childStates (φ s)).foldl (fun e ch =>
            if e.states.any (fun x => d.isDescendant x ch) then e
            else d.addDesc r' (D.moved φ) f ch e) e')
          ((c.childStates s).foldl (fun e ch =>
            if e.states.any (fun x => c.isDescendant x ch) then e
            else c.addDesc r D f ch e) e) := fun s e' e hp h => by
      rw [R.regions s hp]
      refine fold_sees (fun e' e ch _ h => ?_) h
      rw [h.states.any (g := fun x => c.isDescendant x ch) fun x _ => R.isDescendant_eq hc x ch]
      split
      · exact h
      · exact ihD ch e' e h
    refine ⟨fun s e' e h => ?_, fun s stop e' e h => ?_⟩
    · rw [addDesc, addDesc, R.isHistory_eq]
      split
      · exact h
      rw [R.isCompound_eq]
      split
      · rw [R.initial, R.effTargets_eq hr, R.effDefaults_eq hr]
        exact fold_sees (fun e' e x _ h => ihA x (.state s) e' e h)
          (fold_sees (fun e' e x _ h => ihD x e' e h)
            ⟨h.states.ins s, h.defaultEntry.ins s, h.historyContent.union (Image.of_map φ _),
              h.outOfFuel⟩)
      · rw [R.isParallel_eq]
        have start : Sees φ { e' with states := ScxmlCore.ins (φ s) e'.states }
            { e with states := ScxmlCore.ins s e.states } :=
          ⟨h.states.ins s, h.defaultEntry, h.historyContent, h.outOfFuel⟩
        split
        · rename_i hp
          exact regions s _ _ hp start
        · exact start
    · rw [addAnc, addAnc, R.ancestorsWithin_eq hc]
      refine fold_sees (fun e' e a _ h => ?_) h
      have start : Sees φ { e' with states := ScxmlCore.ins (φ a) e'.states }
          { e with states := ScxmlCore.ins a e.states } :=
        ⟨h.states.ins a, h.defaultEntry, h.historyContent, h.outOfFuel⟩
      rw [R.isParallel_eq]
      split
      · rename_i hp
        exact regions a _ _ hp start
      · exact start

omit R in
/-- What one transition, with its domain, adds to an entry. -/
def enterRow (c : Chart) (r : Record) (e : Entering) (td : Transition × Dom) : Entering :=
  (c.effTargets r td.1.targets).foldl (fun e s => c.addAnc r td.2 c.entryFuel s td.2 e)
    ((c.effTargets r td.1.targets).foldl (fun e s => c.addDesc r td.2 c.entryFuel s e)
      { e with historyContent := union e.historyContent (c.effDefaults r td.1.targets) })

theorem enterRow_sees (hc : c.WF) {r' r : Record} (hr : Holds φ r' r) {e' e : Entering}
    (h : Sees φ e' e) {t' t : Transition} (ht : t'.targets = t.targets.map φ) (D : Dom) :
    Sees φ (enterRow d r' e' (t', D.moved φ)) (enterRow c r e (t, D)) := by
  have hf : d.entryFuel = c.entryFuel := by simp only [entryFuel, R.size]
  simp only [enterRow, ht, R.effTargets_eq hr, R.effDefaults_eq hr, hf]
  exact fold_sees (fun e' e x _ h => (R.entry_sees hc hr D _).2 x D e' e h)
    (fold_sees (fun e' e x _ h => (R.entry_sees hc hr D _).1 x e' e h)
      ⟨h.states, h.defaultEntry, h.historyContent.union (Image.of_map φ _), h.outOfFuel⟩)

omit R in
theorem sees_empty : Sees φ {} {} :=
  ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, rfl⟩

omit R in
/-- The transitions that name a target, each with its domain. -/
def withDomains (c : Chart) (r : Record) (ts : List Transition) : List (Transition × Dom) :=
  ts.filterMap (fun t => if t.targets.isEmpty then none else (c.domain r t).map (t, ·))

omit R in
theorem withDomains_cons (c : Chart) (r : Record) (t : Transition) (ts : List Transition) :
    withDomains c r (t :: ts) = if t.targets.isEmpty then withDomains c r ts
      else match c.domain r t with
        | none => withDomains c r ts
        | some D => (t, D) :: withDomains c r ts := by
  simp only [withDomains, List.filterMap_cons]
  split
  · rename_i h
    split at h
    · simp_all
    · cases hd : c.domain r t <;> simp_all
  · rename_i h
    split at h
    · cases h
    · cases hd : c.domain r t <;> simp_all

/-- The entry of a microstep: the domains from the record `r0`, the entry
from the record `r`. -/
theorem entrySet_sees (hc : c.WF) {r0' r0 r' r : Record} (hr0 : Holds φ r0' r0)
    (hr : Holds φ r' r) : ∀ {ts : List Nat}, (∀ t ∈ ts, ∃ s, t ∈ (c.st s).transitions) →
      ∀ {e' e}, Sees φ e' e →
        Sees φ ((withDomains d r0' ((ts.map τ).map d.tr)).foldl (enterRow d r') e')
          ((withDomains c r0 (ts.map c.tr)).foldl (enterRow c r) e)
  | [], _, _, _, h => h
  | t :: ts, ht, e', e, h => by
    obtain ⟨s, hs⟩ := ht t (by simp)
    have ih := fun {e' e} => entrySet_sees hc hr0 hr (ts := ts)
      (fun t h => ht t (by simp [h])) (e' := e') (e := e)
    simp only [List.map_cons, withDomains_cons, R.targets s t hs, List.isEmpty_map,
      R.domain_eq hc hr0 hs]
    split
    · exact ih h
    · cases c.domain r0 (c.tr t) with
      | none => exact ih h
      | some D => exact ih (R.enterRow_sees hc hr h (R.targets s t hs) D)

theorem firstSet_sees (hc : c.WF) :
    Sees φ (d.entrySet [] [({ source := 0, targets := d.initial }, .root)])
      (c.entrySet [] [({ source := 0, targets := c.initial }, .root)]) :=
  R.enterRow_sees hc (r' := []) (r := []) (fun _ => rfl) (sees_empty (φ := φ)) R.first .root

/-! ## The exit -/

omit R in
theorem get?_foldl_set (f : Nat → List Nat) (k : Nat) : ∀ (l : List Nat) (r : Record),
    (l.foldl (fun r h => Record.set r h (f h)) r).get? k = if k ∈ l then some (f k) else r.get? k
  | [], r => by simp
  | h :: l, r => by
    rw [List.foldl_cons, get?_foldl_set f k l, Record.get?_set]
    by_cases hk : k ∈ l <;> by_cases e : k = h <;> simp_all

theorem recordOf_eq (hc : c.WF) (cfg : List Nat) (s h : Nat) :
    d.recordOf (cfg.map φ) (φ s) (φ h) = (c.recordOf cfg s h).map φ := by
  have h1 : (cfg.map φ).filter (fun x => d.isAtomic x && d.isDescendant x (φ s)) =
      (cfg.filter (fun x => c.isAtomic x && c.isDescendant x s)).map φ :=
    filter_map_eq fun x _ => by rw [R.isAtomic_eq, R.isDescendant_eq hc]
  have h2 : (cfg.map φ).filter (fun x => d.parent x == some (φ s)) =
      (cfg.filter (fun x => c.parent x == some s)).map φ :=
    filter_map_eq fun x _ => by
      rw [R.parent, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      cases c.parent x with
      | none => simp
      | some p =>
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨R.inj p s, fun e => e ▸ rfl⟩
  unfold recordOf
  rw [R.kind]
  split
  · exact h1
  · exact h2

theorem recordExits_holds (hc : c.WF) (cfg : List Nat) : ∀ (order : List Nat) {r' r : Record},
    Holds φ r' r → Holds φ (d.recordExits (cfg.map φ) r' (order.map φ)) (c.recordExits cfg r order)
  | [], _, _, h => h
  | s :: order, r', r, h => by
    have step := recordExits_holds hc cfg order (r' := (d.histChildren (φ s)).foldl
        (fun r h => Record.set r h (d.recordOf (cfg.map φ) (φ s) h)) r')
      (r := (c.histChildren s).foldl (fun r h => Record.set r h (c.recordOf cfg s h)) r)
      fun k => by
        have hm : φ k ∈ d.histChildren (φ s) ↔ k ∈ c.histChildren s := by
          simp only [histChildren, List.mem_filter, (R.children s).mem_iff, R.isHistory_eq,
            mem_map_inj R.inj]
        rw [get?_foldl_set, get?_foldl_set, R.recordOf_eq hc, h k]
        by_cases hk : k ∈ c.histChildren s
        · rw [ite_eq_left hk, ite_eq_left (hm.2 hk)]
          rfl
        · rw [ite_eq_right hk, ite_eq_right fun h => hk (hm.1 h)]
    exact step

omit R in
/-- The run `run'` is the run `run` with its states moved by `φ` and its
transitions by `τ`. -/
structure Follows (φ τ : Nat → Nat) (run' run : Run) : Prop where
  config : run'.config = run.config.map φ
  history : Holds φ run'.history run.history
  queue : run'.queue = run.queue
  running : run'.running = run.running
  livelock : run'.livelock = run.livelock
  outOfFuel : run'.outOfFuel = run.outOfFuel
  microsteps : run'.microsteps = run.microsteps
  trace : run'.trace = run.trace.map (Micro.moved φ τ)

theorem exitStates_follows (hc : c.WF) {run' run : Run} (h : Follows φ τ run' run)
    (exit : List Nat) :
    Follows φ τ (d.exitStates run' (exit.map φ)) (c.exitStates run exit) := by
  have fold : ∀ (l : List Nat) {run' run : Run}, Follows φ τ run' run →
      Follows φ τ ((l.map φ).foldl (fun run s =>
          { run with queue := run.queue ++ (d.st s).onExit, config := run.config.erase s }) run')
        (l.foldl (fun run s =>
          { run with queue := run.queue ++ (c.st s).onExit, config := run.config.erase s }) run) := by
    intro l
    induction l with
    | nil => exact fun h => h
    | cons s l ih =>
      intro run' run h
      exact ih ⟨by simp only [h.config, erase_map R.inj], h.history,
        by simp only [h.queue, R.onExit], h.running, h.livelock, h.outOfFuel, h.microsteps,
        h.trace⟩
  unfold exitStates
  rw [← List.map_reverse, h.config]
  exact fold exit.reverse ⟨rfl, R.recordExits_holds hc _ _ h.history, h.queue, h.running,
    h.livelock, h.outOfFuel, h.microsteps, h.trace⟩

/-! ## The events queued on entry -/

omit R in
theorem foldl_append_flatMap (f : Nat → List String) : ∀ (l : List Nat) (q : List String),
    l.foldl (fun q x => q ++ f x) q = q ++ (l.filter (fun x => !(f x).isEmpty)).flatMap f
  | [], q => by simp
  | x :: l, q => by
    rw [List.foldl_cons, foldl_append_flatMap f l, List.filter_cons]
    cases h : f x with
    | nil => simp
    | cons a as => simp [h, List.append_assoc]

omit R in
/-- What two sorted lists queue, when the entries that queue something stand
in the same order. -/
theorem queued_eq {f' f : Nat → List String} {l' l : List Nat} (hi : Image φ l' l)
    (hf : ∀ x ∈ l, f' (φ x) = f x) (hs' : l'.Pairwise (· < ·)) (hs : l.Pairwise (· < ·))
    (hm : ∀ a ∈ l, ∀ b ∈ l, a < b → f a ≠ [] → f b ≠ [] → φ a < φ b) (q : List String) :
    l'.foldl (fun q x => q ++ f' x) q = l.foldl (fun q x => q ++ f x) q := by
  have key : l'.filter (fun x => !(f' x).isEmpty) = (l.filter (fun x => !(f x).isEmpty)).map φ := by
    refine Image.eq_map (fun x => ?_) (hs'.filter _) (hs.filter _) fun a ha b hb hab => ?_
    · simp only [List.mem_filter, hi x]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩
        exact ⟨y, ⟨hy, by rwa [hf y hy] at h⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by rwa [hf y hy]⟩
    · rw [List.mem_filter] at ha hb
      exact hm a ha.1 b hb.1 hab (by simpa using ha.2) (by simpa using hb.2)
  rw [foldl_append_flatMap, foldl_append_flatMap, key, List.flatMap_map]
  congr 1
  exact flatMap_congr fun x hx => hf x (List.mem_filter.1 hx).1

theorem doneEvent_eq (s : Nat) : d.doneEvent (φ s) = c.doneEvent s := by
  rw [doneEvent, doneEvent, R.id]

theorem inFinal_eq (cfg : List Nat) (s : Nat) :
    d.inFinal (cfg.map φ) (φ s) = c.inFinal cfg s := by
  have : ∀ (f s : Nat), d.inFinalAux (cfg.map φ) f (φ s) = c.inFinalAux cfg f s := by
    intro f
    induction f with
    | zero => exact fun _ => rfl
    | succ f ih =>
      intro s
      rw [inFinalAux, inFinalAux, R.isCompound_eq, R.isParallel_eq,
        (R.childStates_image s).any (g := fun x => c.isFinal x && cfg.contains x)
          fun x _ => by rw [R.isFinal_eq, contains_map R.inj],
        (R.childStates_image s).all (g := fun x => c.inFinalAux cfg f x) fun x _ => ih x]
  rw [inFinal, inFinal, R.size, this]

theorem doneWalk_eq (cfg : List Nat) : ∀ l : List Nat,
    d.doneWalk (cfg.map φ) (l.map φ) = c.doneWalk cfg l
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, doneWalk, doneWalk, R.isParallel_eq, R.doneEvent_eq, doneWalk_eq cfg l,
      (R.childStates_image a).all (g := c.inFinal cfg) fun x _ => R.inFinal_eq cfg x]

omit R in
theorem ins_map {s : Nat} : ∀ {l : List Nat}, (∀ b ∈ l, s < b → φ s < φ b) →
    (∀ b ∈ l, b < s → φ b < φ s) → ScxmlCore.ins (φ s) (l.map φ) = (ScxmlCore.ins s l).map φ
  | [], _, _ => rfl
  | y :: l, h1, h2 => by
    have ih := ins_map (l := l) (fun b hb => h1 b (by simp [hb])) fun b hb => h2 b (by simp [hb])
    rw [List.map_cons, ScxmlCore.ins, ScxmlCore.ins]
    rcases Nat.lt_trichotomy s y with h | h | h
    · rw [ite_eq_left (h1 y (by simp) h), ite_eq_left h]
      rfl
    · simp [h]
    · have := h2 y (by simp) h
      have n1 : ¬φ s < φ y := by omega
      have n2 : ¬s < y := by omega
      have n3 : ¬φ s = φ y := by omega
      have n4 : ¬s = y := by omega
      simp [n1, n2, n3, n4, ih]

/-- The content of the defaults of the history children of one state queues the
same events. -/
theorem historyContent_follows {e' e : Entering} (he : Sees φ e' e) (ho' : e'.Ordered)
    (ho : e.Ordered) (s : Nat) (q : List String) :
    (e'.historyContent.filter (fun h => d.parent h == some (φ s))).foldl
        (fun q h => q ++ (d.historyDefault h).2) q =
      (e.historyContent.filter (fun h => c.parent h == some s)).foldl
        (fun q h => q ++ (c.historyDefault h).2) q := by
  have hp : ∀ x, (d.parent (φ x) == some (φ s)) = (c.parent x == some s) := fun x => by
    rw [R.parent, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    cases c.parent x with
    | none => simp
    | some p =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨R.inj p s, fun e => e ▸ rfl⟩
  refine queued_eq (fun x => ?_) (fun x _ => R.content x) (ho'.2.filter _) (ho.2.filter _)
    (fun a ha b hb hab h1 h2 => ?_) q
  · simp only [List.mem_filter, he.historyContent x]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      exact ⟨y, ⟨hy, by rwa [hp] at h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rwa [hp]⟩
  · simp only [List.mem_filter, beq_iff_eq] at ha hb
    exact R.contentOrder a b hab (ha.2.trans hb.2.symm) h1 h2

/-- The entry of one state. -/
theorem enterState_follows (hc : c.WF) {run' run : Run} (h : Follows φ τ run' run)
    {e' e : Entering} (he : Sees φ e' e) (ho' : e'.Ordered) (ho : e.Ordered) {s : Nat}
    (hm : ∀ b ∈ run.config, (s < b → φ s < φ b) ∧ (b < s → φ b < φ s)) :
    Follows φ τ (enterState d e' run' (φ s)) (enterState c e run s) := by
  have hins : ScxmlCore.ins (φ s) run'.config = (ScxmlCore.ins s run.config).map φ := by
    rw [h.config]
    exact ins_map (fun b hb => (hm b hb).1) fun b hb => (hm b hb).2
  unfold enterState
  dsimp only
  rw [hins, h.queue, R.onEntry, contains_image he.defaultEntry R.inj, R.initialRaises,
    R.historyContent_follows he ho' ho, R.isFinal_eq, R.parent]
  split
  · cases c.parent s with
    | none => exact ⟨rfl, h.history, rfl, rfl, h.livelock, h.outOfFuel, h.microsteps, h.trace⟩
    | some p =>
      refine ⟨rfl, h.history, ?_, h.running, h.livelock, h.outOfFuel, h.microsteps, h.trace⟩
      simp only [Option.map_some, R.doneEvent_eq, R.ancestors_eq hc, R.doneWalk_eq]
  · exact ⟨rfl, h.history, rfl, h.running, h.livelock, h.outOfFuel, h.microsteps, h.trace⟩

theorem enterStates_follows (hc : c.WF) {run' run : Run} (h : Follows φ τ run' run)
    {e' e : Entering} (he : Sees φ e' e) (ho' : e'.Ordered) (ho : e.Ordered)
    (hm : ∀ a ∈ (c.enterStates run e).config, ∀ b ∈ (c.enterStates run e).config,
      a < b → φ a < φ b) :
    Follows φ τ (d.enterStates run' e') (c.enterStates run e) ∧ e'.states = e.states.map φ := by
  have hin := (c.enterStates_config run e).1
  have hst : e'.states = e.states.map φ := he.states.eq_map ho'.1 ho.1
    fun a ha b hb => hm a ((hin a).2 (.inr ha)) b ((hin b).2 (.inr hb))
  refine ⟨?_, hst⟩
  rw [enterStates_fold, enterStates_fold, hst]
  have fold : ∀ (l : List Nat) {run' run : Run}, Follows φ τ run' run →
      (∀ a, a ∈ run.config ∨ a ∈ l → ∀ b, b ∈ run.config ∨ b ∈ l → a < b → φ a < φ b) →
      Follows φ τ ((l.map φ).foldl (enterState d e') run') (l.foldl (enterState c e) run) := by
    intro l
    induction l with
    | nil => exact fun h _ => h
    | cons s l ih =>
      intro run' run h hm
      have hs : ∀ {a}, a ∈ (enterState c e run s).config ∨ a ∈ l → a ∈ run.config ∨ a ∈ s :: l :=
        fun ha => by
          rw [(enterState_config e run s).1, mem_ins] at ha
          simpa only [List.mem_cons, or_assoc, or_left_comm] using ha
      exact ih (R.enterState_follows hc h he ho' ho fun b hb =>
          ⟨hm s (by simp) b (.inl hb), hm b (.inl hb) s (by simp)⟩)
        fun a ha b hb => hm a (hs ha) b (hs hb)
  exact fold _ ⟨h.config, h.history, h.queue, h.running, h.livelock, by
    simp only [h.outOfFuel, he.outOfFuel], h.microsteps, h.trace⟩
    fun a ha b hb => hm a ((hin a).2 ha) b ((hin b).2 hb)

/-! ## The selection -/

theorem firstEnabled_eq (hc : c.WF) (g : Guards) (ev : Option String) (s : Nat) :
    d.firstEnabled g ev (φ s) = (c.firstEnabled g ev s).map τ := by
  have hfind : ∀ a, (d.st (φ a)).transitions.find? (fun t => takes ev (d.tr t) && holds g (d.tr t))
      = ((c.st a).transitions.find? (fun t => takes ev (c.tr t) && holds g (c.tr t))).map τ := by
    intro a
    have : ∀ l : List Nat, (∀ t ∈ l, t ∈ (c.st a).transitions) →
        (l.map τ).find? (fun t => takes ev (d.tr t) && holds g (d.tr t)) =
          (l.find? (fun t => takes ev (c.tr t) && holds g (c.tr t))).map τ := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons t l ih =>
        intro hl
        have ht := hl t (by simp)
        have h1 : takes ev (d.tr (τ t)) = takes ev (c.tr t) := by
          simp only [takes, R.descriptors a t ht]
        have h2 : holds g (d.tr (τ t)) = holds g (c.tr t) := by
          simp only [holds, R.guard a t ht]
        rw [List.map_cons, List.find?_cons, List.find?_cons, h1, h2,
          ih fun u hu => hl u (by simp [hu])]
        split <;> rfl
    rw [R.transitions]
    exact this _ fun _ h => h
  unfold firstEnabled
  rw [R.ancestors_eq hc, ← List.map_cons]
  generalize s :: c.ancestors s = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, hfind, ih]
    cases (c.st a).transitions.find? _ <;> rfl

theorem enabled_eq (hc : c.WF) (g : Guards) (cfg : List Nat) (ev : Option String) :
    d.enabled g (cfg.map φ) ev = (c.enabled g cfg ev).map τ := by
  unfold enabled
  rw [filter_map_eq (g := c.isAtomic) fun x _ => R.isAtomic_eq x]
  refine foldl_map_eq (fun acc x _ => ?_) []
  rw [R.firstEnabled_eq hc]
  cases c.firstEnabled g ev x with
  | none => rfl
  | some t => exact addOrd_map R.tinj acc t

omit R in
/-- Every transition of `ts` is one of a state of the chart. -/
def Listed (c : Chart) (ts : List Nat) : Prop := ∀ t ∈ ts, ∃ s, t ∈ (c.st s).transitions

theorem conflict_eq (hc : c.WF) {r' r : Record} (hr : Holds φ r' r) (cfg : List Nat) {a b : Nat}
    (ha : ∃ s, a ∈ (c.st s).transitions) (hb : ∃ s, b ∈ (c.st s).transitions) :
    d.conflict (cfg.map φ) r' (τ a) (τ b) = c.conflict cfg r a b := by
  have him : ∀ t, (∃ s, t ∈ (c.st s).transitions) →
      Image φ (d.exitSet (cfg.map φ) r' [d.tr (τ t)]) (c.exitSet cfg r [c.tr t]) := fun t ht =>
    R.exitSet_image hc hr (Image.of_map φ cfg) (ts := [t]) (by simpa using ht)
  exact (him b hb).any fun x _ => contains_image (him a ha) R.inj x

theorem preempts_eq (hc : c.WF) {r' r : Record} (hr : Holds φ r' r) (cfg : List Nat) {t1 : Nat}
    (h1 : ∃ s, t1 ∈ (c.st s).transitions) (l : List Nat) (hl : Listed c l) :
    d.preempts (cfg.map φ) r' (τ t1) (l.map τ) = (c.preempts cfg r t1 l).map (List.map τ) := by
  induction l with
  | nil => rfl
  | cons t2 l ih =>
    obtain ⟨s1, hs1⟩ := h1
    obtain ⟨s2, hs2⟩ := hl t2 (by simp)
    rw [List.map_cons, preempts, preempts, R.conflict_eq hc hr cfg ⟨s1, hs1⟩ ⟨s2, hs2⟩,
      R.source s1 t1 hs1, R.source s2 t2 hs2, R.isDescendant_eq hc,
      ih fun t ht => hl t (by simp [ht])]
    split
    · split
      · cases c.preempts cfg r t1 l <;> rfl
      · rfl
    · rfl

theorem select_eq (hc : c.WF) {r' r : Record} (hr : Holds φ r' r) (g : Guards) (cfg : List Nat)
    (ev : Option String) :
    d.select g (cfg.map φ) r' ev = (c.select g cfg r ev).map τ := by
  have hl : Listed c (c.enabled g cfg ev) := fun t ht => by
    obtain ⟨s, _, hf⟩ := c.mem_enabled t ht
    obtain ⟨a, _, h⟩ := c.firstEnabled_source hf
    exact ⟨a, h⟩
  unfold select removeConflicting
  rw [R.enabled_eq hc]
  have fold : ∀ (l kept : List Nat), Listed c l → Listed c kept →
      (l.map τ).foldl (fun kept t1 => match d.preempts (cfg.map φ) r' t1 kept with
        | none => kept
        | some gone => kept.filter (fun t => !gone.contains t) ++ [t1]) (kept.map τ) =
      (l.foldl (fun kept t1 => match c.preempts cfg r t1 kept with
        | none => kept
        | some gone => kept.filter (fun t => !gone.contains t) ++ [t1]) kept).map τ := by
    intro l
    induction l with
    | nil => exact fun _ _ _ => rfl
    | cons t l ih =>
      intro kept hl hk
      have ht := hl t (by simp)
      have hl' : Listed c l := fun u hu => hl u (by simp [hu])
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, R.preempts_eq hc hr cfg ht kept hk]
      cases c.preempts cfg r t kept with
      | none => exact ih kept hl' hk
      | some gone =>
        have : (kept.map τ).filter (fun t => !(gone.map τ).contains t) ++ [τ t] =
            (kept.filter (fun t => !gone.contains t) ++ [t]).map τ := by
          rw [filter_map_eq (g := fun t => !gone.contains t)
            fun x _ => by rw [contains_map R.tinj], List.map_append]
          rfl
        simp only [Option.map_some, this]
        refine ih _ hl' fun u hu => ?_
        rcases List.mem_append.1 hu with hu | hu
        · exact hk u (List.mem_filter.1 hu).1
        · exact List.mem_singleton.1 hu ▸ ht
  exact fold _ [] hl (by simp [Listed])

omit R in
/-- A selected transition is one of an active state or an ancestor of one. -/
theorem select_from {g : Guards} {cfg : List Nat} {r : Record} {ev : Option String} {t : Nat}
    (h : t ∈ c.select g cfg r ev) :
    ∃ x ∈ cfg, ∃ a ∈ x :: c.ancestors x, t ∈ (c.st a).transitions := by
  obtain ⟨x, hx, hf⟩ := c.mem_enabled t (c.mem_removeConflicting t h)
  obtain ⟨a, ha, h⟩ := c.firstEnabled_source hf
  exact ⟨x, hx, a, ha, h⟩

/-! ## A microstep -/

omit R in
/-- The entry a microstep makes. -/
def entryOf (c : Chart) (run : Run) (ts : List Nat) : Entering :=
  c.entrySet (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).history
    (withDomains c run.history (ts.map c.tr))

/-- The exit and the entry of a microstep of `d` are those of `c`, moved. -/
theorem exit_entry (hc : c.WF) {run' run : Run} (h : Follows φ τ run' run)
    (hk : ∀ a ∈ run.config, ∀ b ∈ run.config, a < b → φ a < φ b) {ts : List Nat}
    (hlist : Listed c ts) :
    d.exitSet run'.config run'.history ((ts.map τ).map d.tr) =
        (c.exitSet run.config run.history (ts.map c.tr)).map φ ∧
      Sees φ (entryOf d run' (ts.map τ)) (entryOf c run ts) := by
  have hexit : d.exitSet run'.config run'.history ((ts.map τ).map d.tr) =
      (c.exitSet run.config run.history (ts.map c.tr)).map φ := by
    rw [h.config]
    refine (R.exitSet_image hc h.history (Image.of_map φ _) hlist).eq_map
      (d.exitSet_sorted _ _ _) (c.exitSet_sorted _ _ _) fun a ha b hb => ?_
    obtain ⟨-, -, -, -, -, ha, -⟩ := c.mem_exitSet.1 ha
    obtain ⟨-, -, -, -, -, hb, -⟩ := c.mem_exitSet.1 hb
    exact hk a ha b hb
  refine ⟨hexit, ?_⟩
  unfold entryOf
  rw [hexit]
  exact R.entrySet_sees hc h.history
    (R.exitStates_follows hc h (c.exitSet run.config run.history (ts.map c.tr))).history hlist
    (sees_empty (φ := φ))

/-- **A microstep of `d` is the microstep of `c`, moved.** -/
theorem microstepCore_follows (hc : c.WF) {run' run : Run} (h : Follows φ τ run' run)
    (hk : KeepsOrder c φ τ run.config) (g : Guards)
    (ev ev' : Option String)
    (hk' : ∀ a ∈ (c.microstepCore run ev' (c.select g run.config run.history ev)).config,
      ∀ b ∈ (c.microstepCore run ev' (c.select g run.config run.history ev)).config,
        a < b → φ a < φ b) :
    Follows φ τ (d.microstepCore run' ev' (d.select g run'.config run'.history ev))
      (c.microstepCore run ev' (c.select g run.config run.history ev)) := by
  rw [h.config, R.select_eq hc h.history]
  have hlist : ∀ t ∈ c.select g run.config run.history ev, ∃ s, t ∈ (c.st s).transitions :=
    fun t ht => by
      obtain ⟨-, -, a, -, h⟩ := select_from ht
      exact ⟨a, h⟩
  have hnodup := c.select_nodup g run.config run.history ev
  have hrows : ∀ t ∈ c.select g run.config run.history ev,
      ∀ u ∈ c.select g run.config run.history ev, t < u →
        (c.tr t).raises ≠ [] → (c.tr u).raises ≠ [] → τ t < τ u := fun t ht u hu => by
    obtain ⟨x, hx, a, ha, h1⟩ := select_from ht
    obtain ⟨y, hy, b, hb, h2⟩ := select_from hu
    exact hk.rows x hx y hy a ha b hb t h1 u h2
  generalize c.select g run.config run.history ev = ts at *
  obtain ⟨hexit, he⟩ := R.exit_entry hc h hk.states hlist
  have hx := R.exitStates_follows hc h (c.exitSet run.config run.history (ts.map c.tr))
  have hq : ∀ q, d.executeTransitionContent q (ts.map τ) = c.executeTransitionContent q ts := by
    refine fun q => queued_eq (φ := τ) (fun x => ?_) (fun t ht => ?_)
      (documentOrder_sorted ?_) (documentOrder_sorted hnodup) (fun a ha b hb => ?_) q
    · simp only [mem_documentOrder, List.mem_map]
    · obtain ⟨s, hs⟩ := hlist t (mem_documentOrder.1 ht)
      exact R.raises s t hs
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact hnodup.imp fun hne e => hne (R.tinj _ _ e)
    · exact hrows a (mem_documentOrder.1 ha) b (mem_documentOrder.1 hb)
  obtain ⟨f1, f2⟩ := R.enterStates_follows hc (run' :=
      { d.exitStates run' (d.exitSet run'.config run'.history ((ts.map τ).map d.tr)) with
        queue := d.executeTransitionContent
          (d.exitStates run' (d.exitSet run'.config run'.history ((ts.map τ).map d.tr))).queue
          (ts.map τ) })
    (run := { c.exitStates run (c.exitSet run.config run.history (ts.map c.tr)) with
      queue := c.executeTransitionContent
        (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).queue ts })
    (by
      rw [hexit]
      exact ⟨hx.config, hx.history, by rw [hq, hx.queue], hx.running, hx.livelock, hx.outOfFuel,
        hx.microsteps, hx.trace⟩) he (d.entrySet_ordered _ _) (c.entrySet_ordered _ _) hk'
  have hmicro : Micro.mk ev' (ts.map τ)
        (d.exitSet run'.config run'.history ((ts.map τ).map d.tr)).reverse
        (entryOf d run' (ts.map τ)).states =
      Micro.moved φ τ (Micro.mk ev' ts
        (c.exitSet run.config run.history (ts.map c.tr)).reverse (entryOf c run ts).states) := by
    simp only [Micro.moved, hexit, List.map_reverse, f2]
  exact ⟨f1.config, f1.history, f1.queue, f1.running, f1.livelock, f1.outOfFuel,
    congrArg (· + 1) f1.microsteps,
    (congr (congrArg HAppend.hAppend f1.trace) (congrArg (fun m => [m]) hmicro)).trans
      (show _ ++ List.map (Micro.moved φ τ) [_] = _ from List.map_append.symm)⟩

theorem firstEntry_follows (hc : c.WF)
    (hm : ∀ a ∈ c.firstEntry.config, ∀ b ∈ c.firstEntry.config, a < b → φ a < φ b) :
    Follows φ τ d.firstEntry c.firstEntry :=
  (R.enterStates_follows hc (run' := { config := [], history := [] })
    (run := { config := [], history := [] })
    ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (R.firstSet_sees hc)
    (d.entrySet_ordered _ _) (c.entrySet_ordered _ _) hm).1

theorem halted_eq (cfg : List Nat) : d.halted (cfg.map φ) = c.halted cfg := by
  exact (Image.of_map φ cfg).any fun x _ => by
    rw [R.parent, R.isFinal_eq]
    cases c.parent x <;> rfl

theorem nextInternal_eq (hc : c.WF) {r' r : Record} (hr : Holds φ r' r) (g : Guards)
    (cfg : List Nat) : ∀ q : List String, d.nextInternal g (cfg.map φ) r' q =
      (c.nextInternal g cfg r q).map (fun p => (p.1.map τ, p.2))
  | [] => rfl
  | e :: q => by
    rw [nextInternal, nextInternal, R.select_eq hc hr]
    cases h : c.select g cfg r (some e) with
    | nil => exact nextInternal_eq hc hr g cfg q
    | cons t ts => rfl

/-! ## Runs -/

omit R in
/-- What a run is known by while it goes on. -/
structure Under (c : Chart) (run : Run) : Prop where
  reached : c.Reaches run.pair
  running : run.running = true → c.halted run.config = false
  sorted : run.config.Pairwise (· < ·)

omit R in
theorem Under.microstep {run : Run} (hu : Under c run) (hrun : run.running = true) (g : Guards)
    (ev : Option String) (hne : c.select g run.config run.history ev ≠ []) (bound : Nat) :
    Under c (c.microstep bound run ev (c.select g run.config run.history ev)) := by
  unfold Chart.microstep
  split
  · exact ⟨hu.reached, fun h => (nomatch h), hu.sorted⟩
  · have hh := hu.running hrun
    refine ⟨?_, fun hrun' => ?_, ?_⟩
    · rw [microstepCore_pair hu.sorted]
      exact .micro g ev hu.reached hh hne
    · have := microstepCore_running (hu.sorted.imp Nat.ne_of_lt) hh hrun ev
        (c.select g run.config run.history ev)
      rw [hrun'] at this
      simpa using this.symm
    · exact (c.microstepCore_facts run ev _).2.2
        ((c.exitStates_config run _ (hu.sorted.imp Nat.ne_of_lt)).2.1 hu.sorted)

theorem microstep_follows (hc : c.WF) (hk : ∀ p, c.Reaches p → KeepsOrder c φ τ p.config)
    {run' run : Run} (h : Follows φ τ run' run) (hu : Under c run) (hrun : run.running = true)
    (g : Guards) (ev : Option String) (hne : c.select g run.config run.history ev ≠ [])
    (bound : Nat) :
    Follows φ τ (d.microstep bound run' ev (d.select g run'.config run'.history ev))
        (c.microstep bound run ev (c.select g run.config run.history ev)) ∧
      Under c (c.microstep bound run ev (c.select g run.config run.history ev)) := by
  have hu' := hu.microstep hrun g ev hne bound
  refine ⟨?_, hu'⟩
  unfold microstep at hu' ⊢
  rw [h.microsteps]
  split
  · exact ⟨h.config, h.history, h.queue, rfl, rfl, h.outOfFuel, rfl, h.trace⟩
  · rename_i hb
    rw [ite_eq_right hb] at hu'
    exact R.microstepCore_follows hc h (hk _ hu.reached) g ev ev (hk _ hu'.reached).states

theorem macrostepAux_follows (hc : c.WF) (hk : ∀ p, c.Reaches p → KeepsOrder c φ τ p.config)
    (g : Guards) (bound : Nat) : ∀ (f : Nat) {run' run : Run}, Follows φ τ run' run →
      Under c run → Follows φ τ (d.macrostepAux g bound f run') (c.macrostepAux g bound f run) ∧
        Under c (c.macrostepAux g bound f run)
  | 0, _, _, h, hu => ⟨⟨h.config, h.history, h.queue, rfl, h.livelock, rfl, h.microsteps, h.trace⟩,
      ⟨hu.reached, fun h => (nomatch h), hu.sorted⟩⟩
  | f + 1, run', run, h, hu => by
    cases hrun : run.running with
    | false =>
      rw [Embeds.macrostepAux_stopped hrun, Embeds.macrostepAux_stopped (h.running.trans hrun)]
      exact ⟨h, hu⟩
    | true =>
    rw [macrostepAux, macrostepAux, ite_eq_right (by simp [h.running, hrun]),
      ite_eq_right (by simp [hrun])]
    have hsel := fun ev => R.select_eq hc h.history g run.config ev
    rw [← h.config] at hsel
    have hnone := hsel none
    cases h0 : c.select g run.config run.history none with
    | cons t ts =>
      rw [h0] at hnone
      have := R.microstep_follows hc hk h hu hrun g none (by rw [h0]; simp) bound
      rw [h0, hnone] at this
      simp only [hnone, List.map_cons] at this ⊢
      exact macrostepAux_follows hc hk g bound f this.1 this.2
    | nil =>
      rw [h0] at hnone
      simp only [hnone, List.map_nil]
      have hn := R.nextInternal_eq hc h.history g run.config run.queue
      rw [← h.config] at hn
      rw [h.queue, hn]
      rcases Embeds.nextInternal_split (c := c) (g := g) (cfg := run.config) (r := run.history)
        (q := run.queue) with ⟨e, -⟩ | ⟨-, e, rest, -, -, hne, e'⟩
      · simp only [e, Option.map_none]
        exact ⟨⟨h.config, h.history, rfl, h.running, h.livelock, h.outOfFuel, h.microsteps,
          h.trace⟩, ⟨hu.reached, hu.running, hu.sorted⟩⟩
      · simp only [e', Option.map_some]
        have := R.microstep_follows hc hk (run' := { run' with queue := rest })
          (run := { run with queue := rest }) ⟨h.config, h.history, rfl, h.running, h.livelock,
            h.outOfFuel, h.microsteps, h.trace⟩ ⟨hu.reached, hu.running, hu.sorted⟩ hrun g
          (some e) hne bound
        simp only [hsel] at this
        exact macrostepAux_follows hc hk g bound f this.1 this.2

omit R in
theorem firstEntry_under : Under c c.firstEntry :=
  ⟨.first, fun h => by
    have := enterStates_running (c := c) (run := { config := [], history := [] }) rfl
      (c.entrySet [] [({ source := 0, targets := c.initial }, .root)])
    rw [show (c.enterStates { config := [], history := [] }
      (c.entrySet [] [({ source := 0, targets := c.initial }, .root)])).running = true from h]
      at this
    exact (by simpa using this.symm : c.halted _ = false), (c.enterStates_config _ _).2.1 .nil⟩

theorem start_follows (hc : c.WF) (hk : ∀ p, c.Reaches p → KeepsOrder c φ τ p.config)
    (g : Guards) (bound : Nat) :
    Follows φ τ (d.start g bound) (c.start g bound) ∧ Under c (c.start g bound) :=
  R.macrostepAux_follows hc hk g bound _ (R.firstEntry_follows hc (hk _ .first).states)
    firstEntry_under

theorem step_follows (hc : c.WF) (hk : ∀ p, c.Reaches p → KeepsOrder c φ τ p.config)
    {run' run : Run} (h : Follows φ τ run' run) (hu : Under c run) (g : Guards) (bound : Nat)
    (ev : String) : Follows φ τ (d.step g bound run'.pair ev) (c.step g bound run.pair ev) ∧
      Under c (c.step g bound run.pair ev) := by
  have h0 : Follows φ τ (Run.ofPair run'.pair) (Run.ofPair run.pair) :=
    ⟨h.config, h.history, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hh : d.halted run'.pair.config = c.halted run.pair.config := by
    show d.halted run'.config = _
    rw [h.config]
    exact R.halted_eq _
  unfold step
  rw [hh]
  split
  · exact ⟨⟨h.config, h.history, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨hu.reached, fun h => (nomatch h), hu.sorted⟩⟩
  rename_i hh
  have hh : c.halted run.config = false := Bool.eq_false_of_ne_true hh
  have hu0 : Under c (Run.ofPair run.pair) := ⟨hu.reached, fun _ => hh, hu.sorted⟩
  have hsel : d.select g run'.config run'.history (some ev) =
      (c.select g run.config run.history (some ev)).map τ := by
    rw [h.config]
    exact R.select_eq hc h.history g run.config (some ev)
  have hstep := R.microstep_follows hc hk h0 hu0 rfl g (some ev)
  simp only [show ∀ r : Run, (Run.ofPair r.pair).config = r.config from fun _ => rfl,
    show ∀ r : Run, (Run.ofPair r.pair).history = r.history from fun _ => rfl,
    show ∀ r : Run, r.pair.config = r.config from fun _ => rfl,
    show ∀ r : Run, r.pair.history = r.history from fun _ => rfl, hsel] at hstep ⊢
  cases h1 : c.select g run.config run.history (some ev) with
  | nil => exact R.macrostepAux_follows hc hk g bound _ h0 hu0
  | cons t ts =>
    rw [h1] at hstep
    have := hstep (by simp) bound
    exact R.macrostepAux_follows hc hk g bound _ this.1 this.2

/-- **The two charts make the same runs**: for the same guards, bound and
events, macrostep by macrostep, the configuration, the queue, the count of
microsteps, what each microstep did and whether the run halted or hit the
bound are the same but for the positions. -/
theorem runs (hc : c.WF) (hk : ∀ p, c.Reaches p → KeepsOrder c φ τ p.config) (g : Guards)
    (bound : Nat) (events : List (Guards × String)) :
    (d.runs g bound events).length = (c.runs g bound events).length ∧
      ∀ (i : Nat) (r' r : Run), (d.runs g bound events)[i]? = some r' →
        (c.runs g bound events)[i]? = some r → Follows φ τ r' r := by
  have from_ : ∀ (events : List (Guards × String)) {run' run : Run}, Follows φ τ run' run →
      Under c run → (d.runsFrom bound run' events).length = (c.runsFrom bound run events).length ∧
        ∀ (i : Nat) (r' r : Run), (d.runsFrom bound run' events)[i]? = some r' →
          (c.runsFrom bound run events)[i]? = some r → Follows φ τ r' r := by
    intro events
    induction events with
    | nil => exact fun _ _ => ⟨rfl, fun _ _ _ h => by cases h⟩
    | cons e rest ih =>
      intro run' run h hu
      obtain ⟨h1, h2⟩ := R.step_follows hc hk h hu e.1 bound e.2
      obtain ⟨h3, h4⟩ := ih h1 h2
      refine ⟨congrArg (· + 1) h3, fun i r' r e1 e2 => ?_⟩
      cases i with
      | zero =>
        cases e1
        cases e2
        exact h1
      | succ i => exact h4 i r' r e1 e2
  obtain ⟨h1, h2⟩ := R.start_follows hc hk g bound
  obtain ⟨h3, h4⟩ := from_ events h1 h2
  refine ⟨congrArg (· + 1) h3, fun i r' r e1 e2 => ?_⟩
  cases i with
  | zero =>
    cases e1
    cases e2
    exact h1
  | succ i => exact h4 i r' r e1 e2

end Renames
end Chart
end ScxmlCore
