import ScxmlCore.Renames

/-!
# The order of a list of states decides nothing

A list that names states, the initial list of the chart or of a state, the
targets of a transition or those of the default of a history state, is read
as a set: on a chart that is `Chart.HistorySeparated`, two charts that are
the same but for the order of such lists make the same runs
(`Chart.Relisted.runs`), and so they do on any chart whose defaults are apart
when what each microstep of a run enters is (`Chart.Relisted.runs_of_apart`).

That is not plain from Appendix D. It enters the targets in the order of the
list, and enters a region of a parallel state by default unless something
below the region was entered before, so what is entered might depend on
which target comes first. It does not when the states the list stands for
are apart from each other: then each region is entered by default exactly
when no target lies in it (`Chart.listSame_step`).
-/

namespace ScxmlCore

/-- The two lists hold the same states. -/
def SameSet (l' l : List Nat) : Prop := ∀ x, x ∈ l' ↔ x ∈ l

namespace SameSet

variable {l' l : List Nat}

theorem refl (l : List Nat) : SameSet l l := fun _ => Iff.rfl

theorem isEmpty (h : SameSet l' l) : l'.isEmpty = l.isEmpty := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
    List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun x => not_congr (h x)

theorem any (h : SameSet l' l) (f : Nat → Bool) : l'.any f = l.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact exists_congr fun x => and_congr_left fun _ => h x

theorem all (h : SameSet l' l) (f : Nat → Bool) : l'.all f = l.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun x => imp_congr_left (h x)

end SameSet

namespace Chart

/-- The chart `c'` is the chart `c` but for the order of the lists that name
states. -/
structure Relisted (c c' : Chart) : Prop where
  size : c'.size = c.size
  st : ∀ s, c'.st s =
    { c.st s with initial := (c'.st s).initial, historyDefault := (c'.st s).historyDefault }
  tr : ∀ t, c'.tr t = { c.tr t with targets := (c'.tr t).targets }
  first : SameSet c'.initial c.initial
  initial : ∀ s, SameSet (c'.st s).initial (c.st s).initial
  default : ∀ s, SameSet (c'.historyDefault s).1 (c.historyDefault s).1
  content : ∀ s, (c'.historyDefault s).2 = (c.historyDefault s).2
  targets : ∀ t, SameSet (c'.tr t).targets (c.tr t).targets

theorem Relisted.refl (c : Chart) : c.Relisted c :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, .refl _, fun _ => .refl _, fun _ => .refl _, fun _ => rfl,
    fun _ => .refl _⟩

namespace Relisted

variable {c c' : Chart} (R : c.Relisted c')
include R

/-! ## What does not read the lists -/

theorem parent_eq : c'.parent = c.parent := funext fun s => (congrArg State.parent (R.st s) :)

theorem kind_eq : c'.kind = c.kind := funext fun s => (congrArg State.kind (R.st s) :)

theorem isHistory_eq : c'.isHistory = c.isHistory := by
  funext s; simp only [isHistory, R.kind_eq]

theorem isAtomic_eq : c'.isAtomic = c.isAtomic := by
  funext s; simp only [isAtomic, R.kind_eq]

theorem isCompound_eq : c'.isCompound = c.isCompound := by
  funext s; simp only [isCompound, R.kind_eq]

theorem isParallel_eq : c'.isParallel = c.isParallel := by
  funext s; simp only [isParallel, R.kind_eq]

theorem isFinal_eq : c'.isFinal = c.isFinal := by
  funext s; simp only [isFinal, R.kind_eq]

theorem children_eq (s : Nat) : (c'.st s).children = (c.st s).children :=
  (congrArg State.children (R.st s) :)

theorem transitions_eq (s : Nat) : (c'.st s).transitions = (c.st s).transitions :=
  (congrArg State.transitions (R.st s) :)

theorem source_eq (t : Nat) : (c'.tr t).source = (c.tr t).source :=
  (congrArg Transition.source (R.tr t) :)

theorem childStates_eq : c'.childStates = c.childStates := by
  funext s; simp only [childStates, R.children_eq, R.isHistory_eq]

theorem ancestors_eq : c'.ancestors = c.ancestors := by
  funext s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    by_cases h : ∃ p, c.parent s = some p ∧ p < s
    · obtain ⟨p, hp, hlt⟩ := h
      rw [c.ancestors_of_parent hp hlt, c'.ancestors_of_parent (by rwa [R.parent_eq]) hlt, ih p hlt]
    · have h : ∀ p, c.parent s = some p → ¬p < s := fun p hp hlt => h ⟨p, hp, hlt⟩
      rw [c.ancestors_of_not_parent h, c'.ancestors_of_not_parent (by rwa [R.parent_eq])]

theorem isDescendant_eq : c'.isDescendant = c.isDescendant := by
  funext x s; simp only [isDescendant, R.ancestors_eq]

theorem inside_eq : c'.inside = c.inside := by
  funext x d; cases d <;> simp only [inside, R.isDescendant_eq]

theorem ancestorsWithin_eq : c'.ancestorsWithin = c.ancestorsWithin := by
  funext s stop dom
  cases stop <;>
    simp only [ancestorsWithin, properAncestors, R.isDescendant_eq, R.ancestors_eq, R.inside_eq]

theorem histFuel_eq : c'.histFuel = c.histFuel := by simp only [histFuel, R.size]

theorem entryFuel_eq : c'.entryFuel = c.entryFuel := by simp only [entryFuel, R.size]

theorem halted_eq : c'.halted = c.halted := by
  funext cfg; simp only [halted, R.parent_eq, R.isFinal_eq]

theorem doneEvent_eq : c'.doneEvent = c.doneEvent :=
  funext fun s => (congrArg (fun x : State => "done.state." ++ x.id) (R.st s) :)

theorem inFinal_eq : c'.inFinal = c.inFinal := by
  funext cfg s
  have : ∀ f s, c'.inFinalAux cfg f s = c.inFinalAux cfg f s := by
    intro f
    induction f with
    | zero => exact fun _ => rfl
    | succ f ih =>
      intro s
      simp only [inFinalAux, R.isCompound_eq, R.isParallel_eq, R.childStates_eq, R.isFinal_eq, ih]
  simp only [inFinal, R.size, this]

theorem doneWalk_eq (cfg : List Nat) : ∀ l, c'.doneWalk cfg l = c.doneWalk cfg l
  | [] => rfl
  | a :: l => by
    simp only [doneWalk, R.isParallel_eq, R.childStates_eq, R.inFinal_eq, R.doneEvent_eq,
      doneWalk_eq cfg l]

theorem recordExits_eq : c'.recordExits = c.recordExits := by
  funext cfg r order
  simp only [recordExits, recordOf, R.children_eq, R.isHistory_eq, R.kind_eq, R.isAtomic_eq,
    R.isDescendant_eq, R.parent_eq]

theorem exitStates_eq : c'.exitStates = c.exitStates := by
  funext run exit
  have h : ∀ s, (c'.st s).onExit = (c.st s).onExit := fun s => (congrArg State.onExit (R.st s) :)
  simp only [exitStates, R.recordExits_eq, h]

theorem executeTransitionContent_eq :
    c'.executeTransitionContent = c.executeTransitionContent := by
  funext q ts
  have h : ∀ t, (c'.tr t).raises = (c.tr t).raises := fun t =>
    (congrArg Transition.raises (R.tr t) :)
  simp only [executeTransitionContent, h]

/-! ## The effective targets and the domain -/

theorem effTargetsAux_same (r : Record) : ∀ (f : Nat) (seen : List Nat) {l' l : List Nat},
    SameSet l' l → SameSet (c'.effTargetsAux r f seen l') (c.effTargetsAux r f seen l)
  | 0, _, _, _, _ => .refl _
  | f + 1, seen, l', l, h => fun y => by
    have one : ∀ x, y ∈ c'.effOne r f seen x ↔ y ∈ c.effOne r f seen x := fun x => by
      unfold effOne
      rw [R.isHistory_eq]
      split
      · split
        · exact Iff.rfl
        · split
          · exact Iff.rfl
          · exact effTargetsAux_same r f (x :: seen) (R.default x) y
      · exact Iff.rfl
    rw [c'.mem_effTargetsAux, c.mem_effTargetsAux]
    exact exists_congr fun x => and_congr (h x) (one x)

theorem effTargets_same (r : Record) {l' l : List Nat} (h : SameSet l' l) :
    SameSet (c'.effTargets r l') (c.effTargets r l) := by
  rw [effTargets, effTargets, R.histFuel_eq]
  exact R.effTargetsAux_same r _ _ h

omit R in
/-- What `effDefaultsAux` puts in for one state `s` of the list. -/
def defaultsOne (c : Chart) (r : Record) (fuel : Nat) (seen : List Nat) (s : Nat) : List Nat :=
  if c.isHistory s then
    if seen.contains s then []
    else match r.restores s with
      | some _ => []
      | none => s :: c.effDefaultsAux r fuel (s :: seen) (c.historyDefault s).1
  else []

omit R in
theorem mem_effDefaultsAux {r : Record} {fuel : Nat} {seen ts : List Nat} {y : Nat} :
    y ∈ c.effDefaultsAux r (fuel + 1) seen ts ↔ ∃ x ∈ ts, y ∈ defaultsOne c r fuel seen x := by
  rw [effDefaultsAux, mem_foldl_union (Q := fun x y => y ∈ defaultsOne c r fuel seen x)
    (fun acc s => ?_)]
  · simp
  · unfold defaultsOne
    split
    · split
      · simp
      · split
        · simp_all
        · rename_i hr
          simp only [hr, mem_foldl_addOrd]
    · simp

theorem effDefaultsAux_same (r : Record) : ∀ (f : Nat) (seen : List Nat) {l' l : List Nat},
    SameSet l' l → SameSet (c'.effDefaultsAux r f seen l') (c.effDefaultsAux r f seen l)
  | 0, _, _, _, _ => .refl _
  | f + 1, seen, l', l, h => fun y => by
    have one : ∀ x, y ∈ defaultsOne c' r f seen x ↔ y ∈ defaultsOne c r f seen x := fun x => by
      unfold defaultsOne
      rw [R.isHistory_eq]
      split
      · split
        · exact Iff.rfl
        · split
          · exact Iff.rfl
          · rw [List.mem_cons, List.mem_cons,
              effDefaultsAux_same r f (x :: seen) (R.default x) y]
      · exact Iff.rfl
    rw [mem_effDefaultsAux, mem_effDefaultsAux]
    exact exists_congr fun x => and_congr (h x) (one x)

theorem effDefaults_same (r : Record) {l' l : List Nat} (h : SameSet l' l) :
    SameSet (c'.effDefaults r l') (c.effDefaults r l) := by
  rw [effDefaults, effDefaults, R.histFuel_eq]
  exact R.effDefaultsAux_same r _ _ h

theorem isEmpty_eq (t : Nat) : (c'.tr t).targets.isEmpty = (c.tr t).targets.isEmpty :=
  (R.targets t).isEmpty

theorem domain_eq (r : Record) (t : Nat) : c'.domain r (c'.tr t) = c.domain r (c.tr t) := by
  have h := R.effTargets_same r (R.targets t)
  have ht : (c'.tr t).type = (c.tr t).type := (congrArg Transition.type (R.tr t) :)
  simp only [domain, h.isEmpty, h.all, findLCCA, R.source_eq, ht, R.isCompound_eq,
    R.isDescendant_eq, R.ancestors_eq]

theorem exitSet_eq (cfg : List Nat) (r : Record) (ts : List Nat) :
    c'.exitSet cfg r (ts.map c'.tr) = c.exitSet cfg r (ts.map c.tr) := by
  simp only [exitSet, List.foldl_map, R.isEmpty_eq, R.domain_eq, R.inside_eq]

/-! ## The selection -/

theorem conflict_eq : c'.conflict = c.conflict := by
  funext cfg r t1 t2
  have h := fun t => R.exitSet_eq cfg r [t]
  simp only [List.map_cons, List.map_nil] at h
  simp only [conflict, h]

theorem preempts_eq (cfg : List Nat) (r : Record) (t : Nat) :
    ∀ l, c'.preempts cfg r t l = c.preempts cfg r t l
  | [] => rfl
  | u :: l => by
    simp only [preempts, R.conflict_eq, R.isDescendant_eq, R.source_eq, preempts_eq cfg r t l]

theorem select_eq : c'.select = c.select := by
  funext g cfg r ev
  have h1 : ∀ t, takes ev (c'.tr t) = takes ev (c.tr t) := fun t =>
    (congrArg (takes ev ·) (R.tr t) :)
  have h2 : ∀ t, holds g (c'.tr t) = holds g (c.tr t) := fun t => (congrArg (holds g ·) (R.tr t) :)
  simp only [select, removeConflicting, R.preempts_eq, enabled, firstEnabled, R.isAtomic_eq,
    R.ancestors_eq, R.transitions_eq, h1, h2]

theorem nextInternal_eq (g : Guards) (cfg : List Nat) (r : Record) :
    ∀ q, c'.nextInternal g cfg r q = c.nextInternal g cfg r q
  | [] => rfl
  | e :: q => by simp only [nextInternal, R.select_eq, nextInternal_eq g cfg r q]

end Relisted

/-! ## What an entry adds -/

/-- The three sets an entry fills. -/
inductive Slot where
  | states
  | defaults
  | content

def Entering.slot (e : Entering) : Slot → List Nat
  | .states => e.states
  | .defaults => e.defaultEntry
  | .content => e.historyContent

/-- The entry `e'` is the entry `e` with what `P` says added. -/
structure Fills (e' e : Entering) (P : Slot → Nat → Prop) : Prop where
  mem : ∀ k x, x ∈ e'.slot k ↔ x ∈ e.slot k ∨ P k x
  fuel : e'.outOfFuel = e.outOfFuel

section entry

variable (c : Chart)

/-- What the descent from `s` into an empty entry fills. -/
def below (r : Record) (dom : Dom) (f s : Nat) (k : Slot) (x : Nat) : Prop :=
  x ∈ (c.addDesc r dom f s {}).slot k

/-- A region of a parallel ancestor inside `B` of a target of `T` that no
target lies in: what the entry of `T` below `B` enters by default. -/
def Untargeted (B : Dom) (T : List Nat) (ch : Nat) : Prop :=
  ∃ a, c.parent ch = some a ∧ c.isParallel a = true ∧ c.isHistory ch = false ∧
    c.inside a B = true ∧ (∃ t ∈ T, a ∈ c.ancestors t) ∧ ∀ t ∈ T, ¬c.Under t ch

/-- What the entry of the list `T` below `B` adds, at the fuel `f + 1`: what
each target enters, the ancestors of the targets inside `B`, and what each
region without a target enters by default. The order of `T` is not in it. -/
def Entered (r : Record) (dom : Dom) (f : Nat) (B : Dom) (T : List Nat) (k : Slot)
    (x : Nat) : Prop :=
  (∃ t ∈ T, c.below r dom (f + 1) t k x) ∨
  (k = .states ∧ ∃ t ∈ T, x ∈ c.ancestors t ∧ c.inside x B = true) ∨
  ∃ ch, c.Untargeted B T ch ∧ c.below r dom f ch k x

theorem Untargeted.same {B : Dom} {T' T : List Nat} (h : SameSet T' T) {ch : Nat} :
    c.Untargeted B T' ch ↔ c.Untargeted B T ch := by
  simp only [Untargeted, h _]

theorem Entered.same {r : Record} {dom : Dom} {f : Nat} {B : Dom} {T' T : List Nat}
    (h : SameSet T' T) {k : Slot} {x : Nat} :
    c.Entered r dom f B T' k x ↔ c.Entered r dom f B T k x := by
  simp only [Entered, h _, Untargeted.same c h]

/-- An ancestor of a target lies in no region without a target. -/
theorem Untargeted.anc {B : Dom} {T : List Nat} {ch t a : Nat} (hr : c.Untargeted B T ch)
    (ht : t ∈ T) (ha : a ∈ c.ancestors t) (hu : c.Under a ch) : False := by
  obtain ⟨-, -, -, -, -, -, hnot⟩ := hr
  exact hnot t ht (Under.trans c (Or.inr (c.isDescendant_iff.2 ha)) hu)

theorem Untargeted.disjoint {B : Dom} {T : List Nat} {ch1 ch2 x : Nat}
    (h1 : c.Untargeted B T ch1) (h2 : c.Untargeted B T ch2) (hx1 : c.Under x ch1)
    (hx2 : c.Under x ch2) : ch1 = ch2 := by
  obtain ⟨a1, hpa1, -, -, -, ⟨t1, ht1, ha1⟩, -⟩ := id h1
  obtain ⟨a2, hpa2, -, -, -, ⟨t2, ht2, ha2⟩, -⟩ := id h2
  rcases c.under_comparable hx1 hx2 with (h | h) | (h | h)
  · exact h
  · exact (h2.anc c ht1 ha1 (c.parent_under h hpa1)).elim
  · exact h.symm
  · exact (h1.anc c ht2 ha2 (c.parent_under h hpa2)).elim

theorem Untargeted.inside {B : Dom} (hwf : c.WF) {T : List Nat} {ch : Nat}
    (h : c.Untargeted B T ch) : c.inside ch B = true := by
  obtain ⟨a, hpa, -, -, hai, -⟩ := h
  exact c.inside_trans (c.isDescendant_of_parent hwf hpa) hai

theorem Untargeted.not_target {B : Dom} {T E0 : List Nat} (ctx : c.ListCtx B T E0) {ch t x : Nat}
    (hr : c.Untargeted B T ch) (ht : t ∈ T) (hx : c.Under x ch) (hxt : c.Under x t) : False := by
  obtain ⟨a, hpa, -, -, -, ⟨t0, ht0, ha⟩, hnot⟩ := hr
  rcases c.under_comparable hx hxt with (e | h) | h
  · exact hnot t ht (e ▸ Under.refl c _)
  · exact ctx.anc_not_under c ht0 ht ha (c.parent_under h hpa)
  · exact hnot t ht h

theorem ListCtx.same {B : Dom} {T' T E' E : List Nat} (h : c.ListCtx B T E) (ht : SameSet T' T)
    (hn : T'.Nodup) (he : ∀ x ∈ E', x ∈ E) : c.ListCtx B T' E' :=
  ⟨h.kind, hn, fun e => h.ne (List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have := (ht x).2 hx
      simp [e] at this),
    fun x hx y hy => h.compat x ((ht x).1 hx) y ((ht y).1 hy),
    fun t hm => h.tgt t ((ht t).1 hm), fun x hx => h.fresh x (he x hx)⟩

/-- A descent of the chart `c'` from a state whose subtree holds nothing
entered adds what the descent of `c` does from an empty entry. -/
def DescSame (c' : Chart) (r : Record) (dom : Dom) (f : Nat) : Prop :=
  ∀ (s : Nat) (e : Entering), s < c.size → c.isHistory s = false → c.inside s dom = true →
    2 * (c.size - s) < f → (∀ x ∈ e.states, ¬c.Under x s) →
    Fills (c'.addDesc r dom f s e) e (c.below r dom f s)

/-- The entry of a list by the chart `c'` adds what `Entered` says. -/
def ListSame (c' : Chart) (r : Record) (dom : Dom) (f : Nat) : Prop :=
  ∀ (B : Dom) (T : List Nat) (e : Entering), c.ListCtx B T e.states →
    (B = dom ∨ ∃ b, B = .state b ∧ c.inside b dom = true) →
    2 * (c.size - bnd B) + 2 ≤ f + 1 →
    Fills (T.foldl (fun e x => c'.addAnc r dom (f + 1) x B e)
      (T.foldl (fun e x => c'.addDesc r dom (f + 1) x e) e)) e (c.Entered r dom f B T)

/-- What a descent into an empty entry enters, by `DescSpec`. -/
theorem below_spec {r : Record} {dom : Dom} {f : Nat} (hD : c.DescSpec r dom f) {s : Nat}
    (hs : s < c.size) (hh : c.isHistory s = false) (hd : c.inside s dom = true)
    (hf : 2 * (c.size - s) < f) :
    (∀ x, c.below r dom f s .states x → c.Under x s) ∧
      c.Rooted (c.addDesc r dom f s {}).states s := by
  obtain ⟨-, h2, h3⟩ := hD s {} hs hh hd hf (by simp)
  exact ⟨fun x hx => (h2 x hx).resolve_left (by simp), h3⟩

/-- `foldl_pre` from the empty prefix, for a step that asks of the prefix only
that it lies in the list and, in a list without repeats, not the state read. -/
theorem foldl_mem {α : Type} {P : List Nat → α → Prop} {f : α → Nat → α} {l : List Nat} {b : α}
    (h : P [] b) (step : ∀ pre x b, x ∈ l → (∀ y ∈ pre, y ∈ l ∧ (l.Nodup → y ≠ x)) →
      P pre b → P (pre ++ [x]) (f b x)) : P l (l.foldl f b) := by
  refine foldl_pre P l [] b h fun pre x rest b e => step pre x b ?_ fun y hy => ⟨?_, fun hnd => ?_⟩
  all_goals rw [List.nil_append] at e; subst e
  · simp
  · simp [hy]
  · exact (List.nodup_append.1 hnd).2.2 y hy x (by simp)

/-- The descents of a list of targets. -/
theorem targets_same {c' : Chart} {r : Record} {dom : Dom} {f : Nat}
    (hD : c.DescSpec r dom f) (hS : c.DescSame c' r dom f) {B : Dom} {T : List Nat} {e : Entering}
    (ctx : c.ListCtx B T e.states) (hdom : ∀ t ∈ T, c.inside t dom = true)
    (hfuel : ∀ t ∈ T, 2 * (c.size - t) < f) :
    Fills (T.foldl (fun e x => c'.addDesc r dom f x e) e) e
      fun k x => ∃ t ∈ T, c.below r dom f t k x := by
  refine foldl_mem (P := fun pre e' => Fills e' e fun k x => ∃ t ∈ pre, c.below r dom f t k x)
    ⟨by simp, rfl⟩ fun pre t e' htT hpre ⟨hm, hf⟩ => ?_
  obtain ⟨hl, hh, -⟩ := ctx.tgt t htT
  obtain ⟨hm', hf'⟩ := hS t e' hl hh (hdom t htT) (hfuel t htT) fun x hx hu => by
    rcases (hm .states x).1 hx with hx | ⟨u, hu', hx⟩
    · simpa [ctx.fresh x hx] using ctx.inside c htT hu
    · obtain ⟨huT, hne⟩ := hpre u hu'
      have hne := hne ctx.nodup
      obtain ⟨hul, huh, -⟩ := ctx.tgt u huT
      exact ctx.disjoint c huT htT hne
        ((c.below_spec hD hul huh (hdom u huT) (hfuel u huT)).1 x hx) hu
  refine ⟨fun k x => ?_, hf'.trans hf⟩
  rw [hm', hm, or_assoc]
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]

theorem addDesc_of_atomic {r : Record} {dom : Dom} {g s : Nat} {e : Entering}
    (hs : c.isAtomic s = true) :
    c.addDesc r dom (g + 1) s e = { e with states := ins s e.states } := by
  rcases c.kind_cases s with ⟨-, h1, h2, h3⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · rw [addDesc]; simp [h1, h2, h3]
  all_goals simp_all

/-- What the pass over the ancestors keeps: it adds only what `Entered` says,
it keeps the targets and what they entered, and a region without a target
that holds a state holds all it enters by default. -/
structure Between (r : Record) (dom : Dom) (f : Nat) (B : Dom) (T : List Nat) (e e' : Entering) :
    Prop where
  sound : ∀ k, ∀ x ∈ e'.slot k, x ∈ e.slot k ∨ c.Entered r dom f B T k x
  kept : ∀ k, ∀ x ∈ e.slot k, x ∈ e'.slot k
  targets : ∀ t ∈ T, ∀ k x, c.below r dom (f + 1) t k x → x ∈ e'.slot k
  whole : ∀ ch, c.Untargeted B T ch → (∃ x ∈ e'.states, c.Under x ch) →
    ∀ k x, c.below r dom f ch k x → x ∈ e'.slot k
  fuel : e'.outOfFuel = e.outOfFuel

/-- One region of a parallel ancestor of a target. -/
theorem Between.region {c' : Chart} (R : c.Relisted c') (hwf : c.WF) {r : Record} {dom : Dom}
    {f : Nat} (hD1 : c.DescSpec r dom (f + 1)) (hD : c.DescSpec r dom f)
    (hS : c.DescSame c' r dom f) {B : Dom} {T E0 : List Nat} (ctx : c.ListCtx B T E0)
    (hdomT : ∀ t ∈ T, c.inside t dom = true) (hfuel : 2 * (c.size - bnd B) + 2 ≤ f + 1)
    {e e' : Entering} (h : c.Between r dom f B T e e') {t a ch : Nat} (ht : t ∈ T)
    (ha : a ∈ c.ancestors t) (hai : c.inside a B = true) (hpar : c.isParallel a = true)
    (hch : ch ∈ c.childStates a) (hdom : c.inside a dom = true) :
    let e'' := if e'.states.any (fun x => c.isDescendant x ch) then e'
      else c'.addDesc r dom f ch e'
    c.Between r dom f B T e e'' ∧ (∀ k, ∀ x ∈ e'.slot k, x ∈ e''.slot k) ∧
      (c.Untargeted B T ch → ∀ k x, c.below r dom f ch k x → x ∈ e''.slot k) := by
  obtain ⟨hpa, hnh⟩ := (c.mem_childStates_iff hwf).1 hch
  have hcha : c.isDescendant ch a = true := c.isDescendant_of_parent hwf hpa
  have hchi : c.inside ch B = true := c.inside_trans hcha hai
  have hchd : c.inside ch dom = true := c.inside_trans hcha hdom
  have hchl : ch < c.size := c.lt_size_of_parent hpa
  have hb := c.bnd_le hchi
  have hfch : 2 * (c.size - ch) < f := by omega
  split
  · rename_i hskip
    obtain ⟨x, hx, hxd⟩ := List.any_eq_true.1 hskip
    exact ⟨h, fun _ _ hx => hx, fun hU => h.whole ch hU ⟨x, hx, Or.inr hxd⟩⟩
  rename_i hskip
  have nodesc : ∀ x ∈ e'.states, c.isDescendant x ch = false := fun x hx =>
    Bool.eq_false_iff.2 fun hd => hskip (List.any_eq_true.2 ⟨x, hx, hd⟩)
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  -- When `ch` was entered with nothing below it, entering it changes nothing.
  have again : ch ∈ e'.states → c.isAtomic ch = true →
      Fills (c'.addDesc r dom (g + 1) ch e') e' fun _ _ => False := fun hin hat => by
    rw [c'.addDesc_of_atomic (by rwa [R.isAtomic_eq])]
    refine ⟨fun k x => ?_, rfl⟩
    cases k <;> simp only [Entering.slot, or_false]
    rw [mem_ins]
    exact ⟨fun h => h.elim (fun e => e ▸ hin) id, Or.inr⟩
  have unchanged : ∀ {e''}, Fills e'' e' (fun _ _ => False) →
      c.Between r dom (g + 1) B T e e'' ∧ ∀ k, ∀ x ∈ e'.slot k, x ∈ e''.slot k := by
    intro e'' ⟨hm, hf⟩
    have hm : ∀ k x, x ∈ e''.slot k ↔ x ∈ e'.slot k := fun k x => by rw [hm, or_false]
    exact ⟨⟨fun k x hx => h.sound k x ((hm k x).1 hx), fun k x hx => (hm k x).2 (h.kept k x hx),
      fun t ht k x hx => (hm k x).2 (h.targets t ht k x hx),
      fun ch hU ⟨x, hx, hu⟩ k y hy =>
        (hm k y).2 (h.whole ch hU ⟨x, (hm .states x).1 hx, hu⟩ k y hy),
      hf.trans h.fuel⟩, fun k x hx => (hm k x).2 hx⟩
  by_cases hU : c.Untargeted B T ch
  · obtain ⟨hloc, hroot⟩ := c.below_spec hD hchl hnh hchd hfch
    by_cases hin : ∃ x ∈ e'.states, c.Under x ch
    · have hw := h.whole ch hU hin
      have hat := hroot.atomic c hwf hchl hnh fun x hx => nodesc x (hw .states x hx)
      obtain ⟨u1, u2⟩ := unchanged (again (hw .states ch hroot.root) hat)
      exact ⟨u1, u2, fun _ k x hx => u2 k x (hw k x hx)⟩
    · obtain ⟨hm, hf⟩ := hS ch e' hchl hnh hchd hfch fun x hx hu => hin ⟨x, hx, hu⟩
      refine ⟨⟨fun k x hx => ?_, fun k x hx => (hm k x).2 (.inl (h.kept k x hx)),
        fun t ht k x hx => (hm k x).2 (.inl (h.targets t ht k x hx)),
        fun ch' hU' ⟨x, hx, hu⟩ k y hy => ?_, hf.trans h.fuel⟩,
        fun k x hx => (hm k x).2 (.inl hx), fun _ k x hx => (hm k x).2 (.inr hx)⟩
      · rcases (hm k x).1 hx with hx | hx
        · exact h.sound k x hx
        · exact .inr (.inr (.inr ⟨ch, hU, hx⟩))
      · rcases (hm .states x).1 hx with hx | hx
        · exact (hm k y).2 (.inl (h.whole ch' hU' ⟨x, hx, hu⟩ k y hy))
        · obtain rfl := hU.disjoint c hU' (hloc x hx) hu
          exact (hm k y).2 (.inr hy)
  · -- A target lies in `ch`: it is `ch` itself, an atomic state.
    obtain ⟨t', ht', hu⟩ : ∃ t' ∈ T, c.Under t' ch := Classical.byContradiction fun hn =>
      hU ⟨a, hpa, hpar, hnh, hai, ⟨t, ht, ha⟩, fun t' ht' hu => hn ⟨t', ht', hu⟩⟩
    obtain ⟨htl, hth, hti⟩ := ctx.tgt t' ht'
    have hbt := c.bnd_le hti
    obtain ⟨-, hroot⟩ := c.below_spec hD1 htl hth (hdomT t' ht') (by omega)
    have hin := h.targets t' ht' .states t' hroot.root
    rcases hu with rfl | hu
    · have hat := hroot.atomic c hwf hchl hnh fun x hx => nodesc x (h.targets t' ht' .states x hx)
      obtain ⟨u1, u2⟩ := unchanged (again hin hat)
      exact ⟨u1, u2, fun h => absurd h hU⟩
    · simp [nodesc t' hin] at hu

/-- The children of a parallel ancestor of a target, in turn. -/
theorem Between.children {c' : Chart} (R : c.Relisted c') (hwf : c.WF) {r : Record} {dom : Dom}
    {f : Nat} (hD1 : c.DescSpec r dom (f + 1)) (hD : c.DescSpec r dom f)
    (hS : c.DescSame c' r dom f) {B : Dom} {T E0 : List Nat} (ctx : c.ListCtx B T E0)
    (hdomT : ∀ t ∈ T, c.inside t dom = true) (hfuel : 2 * (c.size - bnd B) + 2 ≤ f + 1)
    {e e' : Entering} (h : c.Between r dom f B T e e') {t a : Nat} (ht : t ∈ T)
    (ha : a ∈ c.ancestors t) (hai : c.inside a B = true) (hpar : c.isParallel a = true)
    (hdom : c.inside a dom = true) :
    let e'' := (c.childStates a).foldl (fun e ch =>
      if e.states.any (fun x => c.isDescendant x ch) then e else c'.addDesc r dom f ch e) e'
    c.Between r dom f B T e e'' ∧ (∀ k, ∀ x ∈ e'.slot k, x ∈ e''.slot k) ∧
      ∀ ch ∈ c.childStates a, c.Untargeted B T ch →
        ∀ k x, c.below r dom f ch k x → x ∈ e''.slot k := by
  refine foldl_mem (P := fun pre (e4 : Entering) => c.Between r dom f B T e e4 ∧
    (∀ k, ∀ x ∈ e'.slot k, x ∈ e4.slot k) ∧
    ∀ ch ∈ pre, c.Untargeted B T ch → ∀ k x, c.below r dom f ch k x → x ∈ e4.slot k)
    ⟨h, fun _ _ hx => hx, by simp⟩ fun pre ch e4 hch _ ⟨h4, k4, d4⟩ => ?_
  obtain ⟨q1, q2, q3⟩ := h4.region c R hwf hD1 hD hS ctx hdomT hfuel ht ha hai hpar hch hdom
  exact ⟨q1, fun k x hx => q2 k x (k4 k x hx), List.forall_mem_append.2
    ⟨fun ch' hch' hU k x hx => q2 k x (d4 ch' hch' hU k x hx), List.forall_mem_singleton.2 q3⟩⟩

/-- Entering an ancestor of a target. -/
theorem Between.ancestor {r : Record} {dom : Dom} {f : Nat} {B : Dom} {T : List Nat}
    {e e' : Entering} (h : c.Between r dom f B T e e') {t a : Nat} (ht : t ∈ T)
    (ha : a ∈ c.ancestors t) (hai : c.inside a B = true) :
    c.Between r dom f B T e { e' with states := ins a e'.states } := by
  have mono : ∀ k, ∀ x ∈ e'.slot k, x ∈ ({ e' with states := ins a e'.states } : Entering).slot k :=
    fun k x hx => by
      cases k
      · exact mem_ins.2 (.inr hx)
      · exact hx
      · exact hx
  refine ⟨fun k x hx => ?_, fun k x hx => mono k x (h.kept k x hx),
    fun t ht k x hx => mono k x (h.targets t ht k x hx), fun ch hU ⟨x, hx, hu⟩ k y hy => ?_,
    h.fuel⟩
  · cases k
    · rcases mem_ins.1 hx with rfl | hx
      · exact .inr (.inr (.inl ⟨rfl, t, ht, ha, hai⟩))
      · exact h.sound .states x hx
    · exact h.sound .defaults x hx
    · exact h.sound .content x hx
  · rcases mem_ins.1 hx with rfl | hx
    · exact (hU.anc c ht ha hu).elim
    · exact mono k y (h.whole ch hU ⟨x, hx, hu⟩ k y hy)

/-- **The entry of a list of states apart from each other adds what `Entered`
says**, which does not name the order of the list. -/
theorem listSame_step {c' : Chart} (R : c.Relisted c') (hwf : c.WF) {r : Record} {dom : Dom}
    {f : Nat} (hD1 : c.DescSpec r dom (f + 1)) (hD : c.DescSpec r dom f)
    (hS1 : c.DescSame c' r dom (f + 1)) (hS : c.DescSame c' r dom f) :
    c.ListSame c' r dom f := by
  intro B T e ctx hB hfuel
  have hdomOf : ∀ {x}, c.inside x B = true → c.inside x dom = true := fun hx => by
    rcases hB with rfl | ⟨b, rfl, hbd⟩
    · exact hx
    · exact c.inside_trans hx hbd
  have hdomT : ∀ t ∈ T, c.inside t dom = true := fun t ht => hdomOf (ctx.tgt t ht).2.2
  have hfT : ∀ t ∈ T, 2 * (c.size - t) < f + 1 := fun t ht => by
    have := c.bnd_le (ctx.tgt t ht).2.2
    omega
  obtain ⟨m1, f1⟩ := c.targets_same hD1 hS1 ctx hdomT hfT
  generalize T.foldl (fun e x => c'.addDesc r dom (f + 1) x e) e = e1 at m1 f1
  have start : c.Between r dom f B T e e1 := by
    refine ⟨fun k x hx => ((m1 k x).1 hx).imp_right .inl, fun k x hx => (m1 k x).2 (.inl hx),
      fun t ht k x hx => (m1 k x).2 (.inr ⟨t, ht, hx⟩), fun ch hU ⟨x, hx, hu⟩ => ?_, f1⟩
    exfalso
    rcases (m1 .states x).1 hx with hx | ⟨t, ht, hx⟩
    · simpa [ctx.fresh x hx] using c.inside_of_under hu (hU.inside c hwf)
    · obtain ⟨htl, hth, -⟩ := ctx.tgt t ht
      exact hU.not_target c ctx ht hu ((c.below_spec hD1 htl hth (hdomT t ht) (hfT t ht)).1 x hx)
  -- What is done once an ancestor has been entered.
  have key := foldl_mem (P := fun pre (e' : Entering) => c.Between r dom f B T e e' ∧
      ∀ t ∈ pre, ∀ a ∈ c.ancestors t, c.inside a B = true → a ∈ e'.states ∧
        (c.isParallel a = true → ∀ ch ∈ c.childStates a, c.Untargeted B T ch →
          ∀ k x, c.below r dom f ch k x → x ∈ e'.slot k))
    (f := fun e x => c'.addAnc r dom (f + 1) x B e) (l := T) (b := e1) ⟨start, by simp⟩ ?_
  · obtain ⟨h, done⟩ := key
    refine ⟨fun k x => ⟨h.sound k x, ?_⟩, h.fuel⟩
    rintro (hx | ⟨t, ht, hx⟩ | ⟨rfl, t, ht, ha, hai⟩ | ⟨ch, hU, hx⟩)
    · exact h.kept k x hx
    · exact h.targets t ht k x hx
    · exact (done t ht x ha hai).1
    · obtain ⟨a, hpa, hpar, hnh, hai, ⟨t, ht, ha⟩, -⟩ := id hU
      exact (done t ht a ha hai).2 hpar ch ((c.mem_childStates_iff hwf).2 ⟨hpa, hnh⟩) hU k x hx
  intro pre t e' ht _ ⟨h, done⟩
  have hti := (ctx.tgt t ht).2.2
  -- The ancestors of `t`, in turn.
  have pass := foldl_mem (P := fun pre (e'' : Entering) => c.Between r dom f B T e e'' ∧
      (∀ k, ∀ x ∈ e'.slot k, x ∈ e''.slot k) ∧
      ∀ a ∈ pre, a ∈ e''.states ∧
        (c.isParallel a = true → ∀ ch ∈ c.childStates a, c.Untargeted B T ch →
          ∀ k x, c.below r dom f ch k x → x ∈ e''.slot k))
    (f := fun e a =>
      let e := { e with states := ins a e.states }
      if c.isParallel a then
        (c.childStates a).foldl (fun e ch =>
          if e.states.any (fun x => c.isDescendant x ch) then e
          else c'.addDesc r dom f ch e) e
      else e)
    (l := c.ancestorsWithin t B dom) (b := e') ⟨h, fun _ _ hx => hx, by simp⟩ ?_
  · obtain ⟨p1, p2, p3⟩ := pass
    have e0 : c'.addAnc r dom (f + 1) t B e' = (c.ancestorsWithin t B dom).foldl (fun e a =>
        let e := { e with states := ins a e.states }
        if c.isParallel a then
          (c.childStates a).foldl (fun e ch =>
            if e.states.any (fun x => c.isDescendant x ch) then e
            else c'.addDesc r dom f ch e) e
        else e) e' := by
      rw [addAnc, R.ancestorsWithin_eq, R.isParallel_eq, R.childStates_eq, R.isDescendant_eq]
    rw [e0]
    refine ⟨p1, List.forall_mem_append.2 ⟨fun t' ht' a ha hai => ?_, List.forall_mem_singleton.2
      fun a ha hai => p3 a ((c.mem_ancestorsWithin_iff hti hB).2 ⟨ha, hai⟩)⟩⟩
    obtain ⟨d1, d2⟩ := done t' ht' a ha hai
    exact ⟨p2 .states a d1, fun hp ch hch hU k x hx => p2 k x (d2 hp ch hch hU k x hx)⟩
  intro pre' a e2 ha _ ⟨h2, k2, done2⟩
  obtain ⟨ha, hai⟩ := (c.mem_ancestorsWithin_iff hti hB).1 ha
  have h3 := h2.ancestor c ht ha hai
  have k3 : ∀ k, ∀ x ∈ e2.slot k,
      x ∈ ({ e2 with states := ins a e2.states } : Entering).slot k := fun k x hx => by
    cases k
    · exact mem_ins.2 (.inr hx)
    · exact hx
    · exact hx
  have hain : a ∈ ({ e2 with states := ins a e2.states } : Entering).states :=
    mem_ins.2 (.inl rfl)
  generalize ({ e2 with states := ins a e2.states } : Entering) = e3 at h3 k3 hain
  -- Whatever follows keeps what is done.
  have finish : ∀ {e4 : Entering}, c.Between r dom f B T e e4 →
      (∀ k, ∀ x ∈ e3.slot k, x ∈ e4.slot k) →
      (c.isParallel a = true → ∀ ch ∈ c.childStates a, c.Untargeted B T ch →
        ∀ k x, c.below r dom f ch k x → x ∈ e4.slot k) →
      c.Between r dom f B T e e4 ∧ (∀ k, ∀ x ∈ e'.slot k, x ∈ e4.slot k) ∧
      ∀ a' ∈ pre' ++ [a], a' ∈ e4.states ∧
        (c.isParallel a' = true → ∀ ch ∈ c.childStates a', c.Untargeted B T ch →
          ∀ k x, c.below r dom f ch k x → x ∈ e4.slot k) := by
    intro e4 h4 k4 d4
    have k24 := fun k x hx => k4 k x (k3 k x hx)
    refine ⟨h4, fun k x hx => k24 k x (k2 k x hx), List.forall_mem_append.2
      ⟨fun a' ha' => ?_, List.forall_mem_singleton.2 ⟨k4 .states a hain, d4⟩⟩⟩
    obtain ⟨d1, d2⟩ := done2 a' ha'
    exact ⟨k24 .states a' d1, fun hp ch hch hU k x hx => k24 k x (d2 hp ch hch hU k x hx)⟩
  split
  · rename_i hpar
    obtain ⟨q1, q2, q3⟩ := h3.children c R hwf hD1 hD hS ctx hdomT hfuel ht ha hai hpar (hdomOf hai)
    exact finish q1 q2 fun _ => q3
  · rename_i hpar
    exact finish h3 (fun _ _ hx => hx) fun hp => absurd hp hpar

/-- The regions of a parallel state, each entered by default. -/
theorem children_same {c' : Chart} (hwf : c.WF) {r : Record} {dom : Dom} {f : Nat}
    (hD : c.DescSpec r dom f) (hS : c.DescSame c' r dom f) {s : Nat} (hs : s < c.size)
    (hp : c.isParallel s = true) (hsd : c.inside s dom = true) (hfuel : 2 * (c.size - s) < f + 1)
    {e : Entering} (hfresh : ∀ x ∈ e.states, c.isDescendant x s = false) :
    Fills ((c.childStates s).foldl (fun e ch =>
        if e.states.any (fun x => c.isDescendant x ch) then e else c'.addDesc r dom f ch e) e) e
      fun k x => ∃ ch ∈ c.childStates s, c.below r dom f ch k x := by
  have hnd : (c.childStates s).Nodup := by
    have := c.treeOk_of hwf hs
    simp only [treeOk, Bool.and_eq_true] at this
    exact ((increasing_pairwise this.1.1.2).sublist List.filter_sublist).imp Nat.ne_of_lt
  refine foldl_mem (P := fun pre e' => Fills e' e fun k x => ∃ ch ∈ pre, c.below r dom f ch k x)
    ⟨by simp, rfl⟩ fun pre ch e' hch hpre ⟨hm, hf⟩ => ?_
  have child : ∀ {y}, y ∈ c.childStates s → c.parent y = some s ∧ c.isHistory y = false ∧
      y < c.size ∧ c.isDescendant y s = true ∧ 2 * (c.size - y) < f := fun hy => by
    obtain ⟨h1, h2⟩ := (c.mem_childStates_iff hwf).1 hy
    have h3 := c.isDescendant_of_parent hwf h1
    have := c.lt_of_isDescendant h3
    have := c.lt_size_of_parent h1
    exact ⟨h1, h2, this, h3, by omega⟩
  obtain ⟨hcp, hch', hcl, hcd, hcf⟩ := child hch
  have fresh : ∀ x ∈ e'.states, ¬c.Under x ch := fun x hx hu => by
    rcases (hm .states x).1 hx with hx | ⟨u, hu', hx⟩
    · have := hfresh x hx
      rw [c.desc_of_under_desc hu hcd] at this
      cases this
    · obtain ⟨huc, hne⟩ := hpre u hu'
      have hne := hne hnd
      obtain ⟨hup, huh, hul, hud, huf⟩ := child huc
      exact (c.apart_children hwf hp hup hcp hne).disjoint c hne
        ((c.below_spec hD hul huh (c.inside_trans hud hsd) huf).1 x hx) hu
  have noskip : ¬(e'.states.any fun x => c.isDescendant x ch) = true := fun h => by
    obtain ⟨x, hx, hd⟩ := List.any_eq_true.1 h
    exact fresh x hx (Or.inr hd)
  simp only [noskip, Bool.false_eq_true, ite_false]
  obtain ⟨hm', hf'⟩ := hS ch e' hcl hch' (c.inside_trans hcd hsd) hcf fresh
  refine ⟨fun k x => ?_, hf'.trans hf⟩
  rw [hm', hm, or_assoc]
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]

theorem descSame_step {c' : Chart} (R : c.Relisted c') (hwf : c.WF) (hent : c.EntrySeparated)
    {r : Record} (hr : c.RecordGood r) {dom : Dom} (hnb : c.NestBelow r dom) {f : Nat}
    (hD : c.DescSpec r dom f)
    (hL : ∀ f', f = f' + 1 → c.ListSame c' r dom f' ∧ c.ListSame c r dom f')
    (hS : c.DescSame c' r dom f) (hS0 : c.DescSame c r dom f) :
    c.DescSame c' r dom (f + 1) := by
  intro s e hs hnh hsdom hfuel hfresh
  -- From `e` and from nothing, the same is added.
  have join : ∀ {e1 e0 a b : Entering} {P P0 : Slot → Nat → Prop}, Fills a e1 P → Fills b e0 P0 →
      (∀ k x, P k x ↔ P0 k x) → (∀ k x, x ∈ e1.slot k ↔ x ∈ e.slot k ∨ x ∈ e0.slot k) →
      e1.outOfFuel = e.outOfFuel → Fills a e fun k x => x ∈ b.slot k := by
    intro e1 e0 a b P P0 ha hb hP h1 hf
    refine ⟨fun k x => ?_, ha.fuel.trans hf⟩
    rw [ha.mem, hb.mem, h1, hP, or_assoc]
  have hfresh0 : ∀ x ∈ ({} : Entering).states, ¬c.Under x s := by simp
  unfold below
  rw [addDesc, addDesc]
  simp only [R.isHistory_eq, hnh, Bool.false_eq_true, ite_false, R.isCompound_eq,
    R.isParallel_eq]
  rcases c.kind_cases s with ⟨hat, hnc, hnp, -⟩ | ⟨hc, -, hnp, -⟩ | ⟨hp, -, hnc, -⟩ | ⟨hh, -⟩
  · simp only [hnc, hnp, Bool.false_eq_true, ite_false]
    refine ⟨fun k x => ?_, rfl⟩
    cases k <;> simp only [Entering.slot, List.not_mem_nil, or_false]
    simp only [mem_ins, List.not_mem_nil, or_false]
    exact or_comm
  · simp only [hc, ite_true]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨hL, hL0⟩ := hL f' rfl
    have hT := R.effTargets_same r (R.initial s)
    have hB : (Dom.state s = dom ∨ ∃ b, Dom.state s = .state b ∧ c.inside b dom = true) :=
      Or.inr ⟨s, rfl, hsdom⟩
    have ctx := (c.initial_ctx hwf hent hr hnb hs hc hsdom hfresh).same c hT
      (c'.effTargetsAux_nodup r _ _ _) fun _ hx => hx
    have ctx0 := c.initial_ctx hwf hent hr hnb hs hc hsdom hfresh0
    refine join (hL (.state s) _ ⟨ins s e.states, ins s e.defaultEntry,
        union e.historyContent (c'.effDefaults r (c'.st s).initial), e.outOfFuel⟩ ctx hB
        (by simp only [bnd]; omega))
      (hL0 (.state s) _ ⟨ins s [], ins s [],
        union [] (c.effDefaults r (c.st s).initial), false⟩ ctx0 hB (by simp only [bnd]; omega))
      (fun k x => Entered.same c hT) (fun k x => ?_) rfl
    cases k <;> simp only [Entering.slot, mem_ins, mem_union, List.not_mem_nil, or_false, false_or]
    · exact or_comm
    · exact or_comm
    · rw [R.effDefaults_same r (R.initial s) x]
  · simp only [hnc, hp, Bool.false_eq_true, ite_false, ite_true, R.childStates_eq,
      R.isDescendant_eq]
    have fresh1 : ∀ {l : List Nat}, (∀ x ∈ l, ¬c.Under x s) →
        ∀ x ∈ ins s l, c.isDescendant x s = false := fun h x hx => by
      rcases mem_ins.1 hx with rfl | hx
      · exact c.not_desc_self _
      · exact Bool.eq_false_iff.2 fun hd => h x hx (Or.inr hd)
    refine join (c.children_same hwf hD hS hs hp hsdom hfuel
        (e := { e with states := ins s e.states }) (fresh1 hfresh))
      (c.children_same hwf hD hS0 hs hp hsdom hfuel
        (e := { ({} : Entering) with states := ins s [] }) (fresh1 hfresh0))
      (fun _ _ => Iff.rfl) (fun k x => ?_) rfl
    cases k <;> simp only [Entering.slot, mem_ins, List.not_mem_nil, or_false]
    exact or_comm
  · simp [hh] at hnh

theorem entry_same (hwf : c.WF) (hent : c.EntrySeparated) {r : Record} (hr : c.RecordGood r)
    {dom : Dom} (hnb : c.NestBelow r dom) : ∀ (f : Nat) {c' : Chart}, c.Relisted c' →
      c.DescSame c' r dom f ∧ ∀ f', f = f' + 1 → c.ListSame c' r dom f'
  | 0, _, _ => ⟨fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => nomatch h⟩
  | f + 1, c', R => by
    obtain ⟨hS, hL⟩ := entry_same hwf hent hr hnb f R
    obtain ⟨hS0, hL0⟩ := entry_same hwf hent hr hnb f (.refl c)
    have hD := fun f => (c.entry_spec hwf hent hr dom hnb f).1
    have h1 := c.descSame_step R hwf hent hr hnb (hD f)
      (fun f' e => ⟨hL f' e, hL0 f' e⟩) hS hS0
    refine ⟨h1, fun f' e => ?_⟩
    cases e
    exact c.listSame_step R hwf (hD _) (hD _) h1 hS

end entry

namespace Relisted

variable {c c' : Chart} (R : c.Relisted c')
include R

/-- What `entrySet_spec` asks of a row and its domain, for the record `r`. -/
abbrev RowGood (c : Chart) (r : Record) (td : Transition × Dom) : Prop :=
  (∀ x ∈ td.1.targets, x < c.size) ∧
    c.Compatible (c.effTargets r td.1.targets) ∧ td.1.targets ≠ [] ∧
    (td.2 = .root ∨ ∃ a, td.2 = .state a ∧ c.isCompound a = true) ∧
    ∀ y ∈ c.effTargets r td.1.targets, c.inside y td.2 = true

/-- One row enters the same whatever the order of its targets, below a domain
nothing was entered in, and only states inside the domain. -/
theorem enterRow_same (hwf : c.WF) (hent : c.EntrySeparated) {r : Record} (hr : c.RecordGood r)
    {t' t : Transition} (ht : SameSet t'.targets t.targets) {d : Dom} (hnb : c.NestBelow r d)
    (hd : RowGood c r (t, d)) {e' e : Entering} (h : Fills e' e fun _ _ => False)
    (fresh : ∀ x ∈ e.states, c.inside x d = false) :
    Fills (Renames.enterRow c' r e' (t', d)) (Renames.enterRow c r e (t, d)) (fun _ _ => False) ∧
      ∀ x ∈ (Renames.enterRow c r e (t, d)).states, x ∈ e.states ∨ c.inside x d = true := by
  obtain ⟨hlt, hgood, hne, hkind, hins⟩ := hd
  have hT := R.effTargets_same r ht
  have hcall := Call.top c hwf hlt
  have ctx : c.ListCtx d (c.effTargets r t.targets) e.states :=
    ⟨hkind, c.effTargetsAux_nodup r _ _ _, c.eff_ne_nil hwf hcall hne, hgood,
      fun y hy => by
        obtain ⟨y1, y2, -⟩ := (c.eff_facts hwf hr _ _ _ hcall).1 y hy
        exact ⟨y1, y2, hins y hy⟩, fresh⟩
  have ctx' := ctx.same c (E' := e'.states) hT (c'.effTargetsAux_nodup r _ _ _)
    fun x hx => ((h.mem .states x).1 hx).resolve_right id
  have hfuel := c.entryFuel_ge d
  obtain ⟨f, hf⟩ : ∃ f, c.entryFuel = f + 1 := ⟨c.entryFuel - 1, by omega⟩
  have hS := fun {c' : Chart} (R : c.Relisted c') =>
    (c.entry_same hwf hent hr hnb c.entryFuel R).2 f hf
  have a1 := hS R d _
    { e' with historyContent := union e'.historyContent (c'.effDefaults r t'.targets) } ctx'
    (.inl rfl) (by omega)
  have a2 := hS (.refl c) d _
    { e with historyContent := union e.historyContent (c.effDefaults r t.targets) } ctx
    (.inl rfl) (by omega)
  rw [← hf] at a1 a2
  refine ⟨?_, ((c.entry_spec hwf hent hr d hnb c.entryFuel).2 d _
    { e with historyContent := union e.historyContent (c.effDefaults r t.targets) } ctx
    (.inl rfl) hfuel).2.1⟩
  unfold Renames.enterRow
  rw [R.entryFuel_eq]
  refine ⟨fun k x => ?_, a1.fuel.trans (h.fuel.trans a2.fuel.symm)⟩
  rw [a1.mem, a2.mem, Entered.same c hT, or_false]
  refine or_congr_left ?_
  have hm := fun k => (h.mem k x).trans (iff_of_eq (or_false _))
  cases k
  · exact hm .states
  · exact hm .defaults
  · show x ∈ union _ _ ↔ x ∈ union _ _
    rw [mem_union, mem_union, R.effDefaults_same r ht x]
    exact or_congr_left (hm .content)

/-- **The entry of a microstep does not read the order of the lists.** Each
element of `L` is a transition of `c'`, the same of `c`, and their domain. -/
theorem entrySet_same (hwf : c.WF) (hent : c.EntrySeparated) {r : Record}
    (hr : c.RecordGood r) (L : List (Transition × Transition × Dom))
    (hL : ∀ x ∈ L, SameSet x.1.targets x.2.1.targets)
    (hpw : (L.map Prod.snd).Pairwise (fun a b => c.DomApart a.2 b.2))
    (hnb : ∀ td ∈ L.map Prod.snd, c.NestBelow r td.2)
    (hd : ∀ td ∈ L.map Prod.snd, (∀ x ∈ td.1.targets, x < c.size) ∧
      c.Compatible (c.effTargets r td.1.targets) ∧ td.1.targets ≠ [] ∧
      (td.2 = .root ∨ ∃ a, td.2 = .state a ∧ c.isCompound a = true) ∧
      ∀ y ∈ c.effTargets r td.1.targets, c.inside y td.2 = true) :
    Fills (c'.entrySet r (L.map fun x => (x.1, x.2.2))) (c.entrySet r (L.map Prod.snd))
      fun _ _ => False := by
  unfold entrySet
  rw [List.foldl_map, List.foldl_map]
  -- The two entries after a prefix of the list, side by side.
  have key : ∀ (L : List (Transition × Transition × Dom)) (e' e : Entering),
      (∀ x ∈ L, SameSet x.1.targets x.2.1.targets ∧ c.NestBelow r x.2.2 ∧ RowGood c r x.2) →
      L.Pairwise (fun a b => c.DomApart a.2.2 b.2.2) → Fills e' e (fun _ _ => False) →
      (∀ x ∈ e.states, ∀ y ∈ L, c.inside x y.2.2 = false) →
      Fills (L.foldl (fun e x => Renames.enterRow c' r e (x.1, x.2.2)) e')
        (L.foldl (fun e x => Renames.enterRow c r e x.2) e) fun _ _ => False := by
    intro L
    induction L with
    | nil => exact fun _ _ _ _ h _ => h
    | cons x L ih =>
      intro e' e hL hpw h fresh
      obtain ⟨⟨ht, hnb, hd⟩, hL⟩ := List.forall_mem_cons.1 hL
      obtain ⟨hx, hpw⟩ := List.pairwise_cons.1 hpw
      obtain ⟨h1, h2⟩ := R.enterRow_same hwf hent hr ht hnb hd h fun y hy =>
        fresh y hy x (List.mem_cons_self ..)
      refine ih _ _ hL hpw h1 fun y hy z hz => ?_
      rcases h2 y hy with hy | hy
      · exact fresh y hy z (List.mem_cons_of_mem _ hz)
      · exact Bool.eq_false_iff.2 ((hx z hz).disjoint c hy)
  have hm : ∀ {x}, x ∈ L → x.2 ∈ L.map Prod.snd := fun hx => List.mem_map.2 ⟨_, hx, rfl⟩
  exact key L {} {} (fun x hx => ⟨hL x hx, hnb _ (hm hx), hd _ (hm hx)⟩)
    (by rwa [List.pairwise_map] at hpw) ⟨by simp, rfl⟩ (by simp)

theorem enterStates_eq (run : Run) {e' e : Entering} (h : Fills e' e fun _ _ => False)
    (ho' : e'.Ordered) (ho : e.Ordered) :
    c'.enterStates run e' = c.enterStates run e ∧ e'.states = e.states := by
  have hm := fun k x => (h.mem k x).trans (iff_of_eq (or_false _))
  have h1 : e'.states = e.states := sorted_ext ho'.1 ho.1 (hm .states)
  have h2 : e'.historyContent = e.historyContent := sorted_ext ho'.2 ho.2 (hm .content)
  have h3 : ∀ s, e'.defaultEntry.contains s = e.defaultEntry.contains s := fun s => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact hm .defaults s
  have s1 : ∀ s, (c'.st s).onEntry = (c.st s).onEntry := fun s =>
    (congrArg State.onEntry (R.st s) :)
  have s2 : ∀ s, (c'.st s).initialRaises = (c.st s).initialRaises := fun s =>
    (congrArg State.initialRaises (R.st s) :)
  refine ⟨?_, h1⟩
  simp only [enterStates, h1, h2, h3, h.fuel, s1, s2, R.content, R.parent_eq, R.isFinal_eq,
    R.doneEvent_eq, R.doneWalk_eq, R.ancestors_eq]

theorem firstEntry_eq (hwf : c.WF) (hent : c.EntrySeparated) :
    c'.firstEntry = c.firstEntry := by
  have hchart := hwf.1
  simp only [chartOk, Bool.and_eq_true, decide_eq_true_eq] at hchart
  have hne : c.initial ≠ [] := by simpa using hchart.1.1.1.2
  refine (R.enterStates_eq _ (R.entrySet_same hwf hent c.recordGood_nil
    [({ source := 0, targets := c'.initial }, { source := 0, targets := c.initial }, .root)]
    (by simpa using R.first) (List.pairwise_singleton _ _) (fun td _ => c.nestBelow_nil td.2)
    fun td htd => ?_) (c'.entrySet_ordered _ _) (c.entrySet_ordered _ _)).1
  rw [List.mem_singleton.1 htd]
  exact ⟨fun x hx => c.initial_lt hwf hx,
    fun x hx y hy => c.allApart_iff.1 hent.1 x hx y hy, hne, Or.inl rfl, fun _ _ => rfl⟩

/-- **A microstep does not read the order of the lists** when what it enters
is apart: the transitions of a list that is free of conflict, each with its
source active, taken from a legal configuration. -/
theorem microstepCore_of_rows (hwf : c.WF) (hent : c.EntrySeparated) {run : Run}
    (hcfg : c.Legal run.config) (hsort : run.config.Pairwise (· < ·))
    (hr : c.RecordGood run.history) (hinv : c.NestInv run.config run.history) {ts : List Nat}
    (hsel : ∀ i ∈ ts, (c.tr i).source ∈ run.config ∧ i < c.tsize)
    (hcf : ts.Pairwise (fun a b => c.conflict run.config run.history a b = false))
    (hrow : c.RowsApart run.pair ts) (ev' : Option String) :
    c'.microstepCore run ev' ts = c.microstepCore run ev' ts := by
  let L := ts.filterMap fun i => if (c.tr i).targets.isEmpty then none
    else (c.domain run.history (c.tr i)).map fun d => (c'.tr i, c.tr i, d)
  have e2 : L.map Prod.snd = (ts.map c.tr).filterMap (fun t =>
      if t.targets.isEmpty then none else (c.domain run.history t).map (t, ·)) := by
    rw [List.map_filterMap, List.filterMap_map]
    refine congrArg (List.filterMap · ts) (funext fun i => ?_)
    simp only [Function.comp]
    split
    · rfl
    · cases c.domain run.history (c.tr i) <;> rfl
  have e1 : L.map (fun x => (x.1, x.2.2)) = (ts.map c'.tr).filterMap (fun t =>
      if t.targets.isEmpty then none else (c'.domain run.history t).map (t, ·)) := by
    rw [List.map_filterMap, List.filterMap_map]
    refine congrArg (List.filterMap · ts) (funext fun i => ?_)
    simp only [Function.comp, R.isEmpty_eq, R.domain_eq]
    split
    · rfl
    · cases c.domain run.history (c.tr i) <;> rfl
  have hL : ∀ x ∈ L, SameSet x.1.targets x.2.1.targets := fun x hx => by
    obtain ⟨i, -, hx⟩ := List.mem_filterMap.1 hx
    split at hx
    · cases hx
    · obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact R.targets i
  obtain ⟨-, -, hpw, -, hr1, -, hnb, -, hd⟩ :=
    c.microstep_domains (p := run.pair) hwf hcfg hsort hr hinv hsel hcf e2.symm
  have hist : (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).history =
      c.recordExits run.config run.history
        (c.exitSet run.config run.history (ts.map c.tr)).reverse :=
    (c.exitStates_config run _ (hsort.imp Nat.ne_of_lt)).2.2
  simp only [Run.pair] at hr1 hnb hd
  rw [← hist] at hr1 hnb hd
  have he := R.entrySet_same hwf hent hr1 L hL hpw hnb (hd hrow)
  unfold microstepCore
  dsimp only
  rw [R.exitSet_eq, R.exitStates_eq, R.executeTransitionContent_eq, ← e1, ← e2]
  obtain ⟨f1, f2⟩ := R.enterStates_eq
    { c.exitStates run (c.exitSet run.config run.history (ts.map c.tr)) with
      queue := c.executeTransitionContent
        (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).queue ts } he
    (c'.entrySet_ordered _ _) (c.entrySet_ordered _ _)
  rw [f1, f2]

/-- So it does from any pair a run reaches, when what each microstep of a run
enters is apart. -/
theorem microstepCore_eq (hwf : c.WF) (hent : c.EntrySeparated)
    (happ : c.MeetsApart) {run : Run}
    (h : c.Reaches run.pair) (hh : c.halted run.config = false) (g : Guards) (ev ev' : Option String) :
    c'.microstepCore run ev' (c.select g run.config run.history ev) =
      c.microstepCore run ev' (c.select g run.config run.history ev) :=
  have ⟨hcfg, hsort, hr, hinv⟩ := happ.reaches_good c hwf hent h
  R.microstepCore_of_rows hwf hent hcfg hsort hr hinv
    (fun _ hi => c.select_source hwf hcfg hi) (c.select_conflictFree g _ _ ev)
    (happ _ h hh g ev) ev'

/-! ## Runs -/

theorem microstep_eq (hwf : c.WF) (hent : c.EntrySeparated)
    (happ : c.MeetsApart) {run : Run}
    (hu : Renames.Under c run) (hrun : run.running = true) (g : Guards) (ev : Option String)
    (hne : c.select g run.config run.history ev ≠ []) (bound : Nat) :
    c'.microstep bound run ev (c.select g run.config run.history ev) =
        c.microstep bound run ev (c.select g run.config run.history ev) ∧
      Renames.Under c (c.microstep bound run ev (c.select g run.config run.history ev)) := by
  refine ⟨?_, hu.microstep hrun g ev hne bound⟩
  unfold microstep
  split
  · rfl
  · exact R.microstepCore_eq hwf hent happ hu.reached (hu.running hrun) g ev ev

theorem macrostepAux_eq (hwf : c.WF) (hent : c.EntrySeparated)
    (happ : c.MeetsApart) (g : Guards) (bound : Nat) :
    ∀ (f : Nat) {run : Run}, Renames.Under c run →
      c'.macrostepAux g bound f run = c.macrostepAux g bound f run ∧
        Renames.Under c (c.macrostepAux g bound f run)
  | 0, _, hu => ⟨rfl, hu.reached, fun h => (nomatch h), hu.sorted⟩
  | f + 1, run, hu => by
    cases hrun : run.running with
    | false =>
      rw [Embeds.macrostepAux_stopped hrun, Embeds.macrostepAux_stopped hrun]
      exact ⟨rfl, hu⟩
    | true =>
    rw [macrostepAux, macrostepAux, ite_eq_right (by simp [hrun]), ite_eq_right (by simp [hrun]),
      R.select_eq, R.nextInternal_eq]
    cases h0 : c.select g run.config run.history none with
    | cons t ts =>
      have := R.microstep_eq hwf hent happ hu hrun g none (by rw [h0]; simp) bound
      rw [h0] at this
      dsimp only
      rw [this.1]
      exact macrostepAux_eq hwf hent happ g bound f this.2
    | nil =>
      rcases Embeds.nextInternal_split (c := c) (g := g) (cfg := run.config) (r := run.history)
        (q := run.queue) with ⟨e, -⟩ | ⟨-, e, rest, -, -, hne, e'⟩
      · rw [e]
        exact ⟨rfl, hu.reached, hu.running, hu.sorted⟩
      · rw [e']
        have := R.microstep_eq hwf hent happ (run := { run with queue := rest })
          ⟨hu.reached, hu.running, hu.sorted⟩ hrun g (some e) hne bound
        dsimp only at this ⊢
        rw [this.1]
        exact macrostepAux_eq hwf hent happ g bound f this.2

theorem step_eq (hwf : c.WF) (hent : c.EntrySeparated)
    (happ : c.MeetsApart) {run : Run} (hu : Renames.Under c run)
    (g : Guards) (bound : Nat) (ev : String) :
    c'.step g bound run.pair ev = c.step g bound run.pair ev ∧
      Renames.Under c (c.step g bound run.pair ev) := by
  unfold step
  rw [R.halted_eq, R.select_eq]
  split
  · exact ⟨rfl, hu.reached, fun h => (nomatch h), hu.sorted⟩
  rename_i hh
  have hu0 : Renames.Under c (Run.ofPair run.pair) :=
    ⟨hu.reached, fun _ => Bool.eq_false_of_ne_true hh, hu.sorted⟩
  have hstep := R.microstep_eq hwf hent happ hu0 rfl g (some ev)
  rw [show c.select g (Run.ofPair run.pair).config (Run.ofPair run.pair).history (some ev) =
    c.select g run.pair.config run.pair.history (some ev) from rfl] at hstep
  cases h1 : c.select g run.pair.config run.pair.history (some ev) with
  | nil => exact R.macrostepAux_eq hwf hent happ g bound _ hu0
  | cons t ts =>
    rw [h1] at hstep
    have := hstep (by simp) bound
    dsimp only
    rw [this.1]
    exact R.macrostepAux_eq hwf hent happ g bound _ this.2

/-- **The order of the lists that name states decides nothing** when what each
microstep of a run enters is apart: every run is the same run whatever the
order of these lists. -/
theorem runs_of_apart (hwf : c.WF) (hent : c.EntrySeparated)
    (happ : c.MeetsApart) (g : Guards) (bound : Nat)
    (events : List (Guards × String)) : c'.runs g bound events = c.runs g bound events := by
  have from_ : ∀ (events : List (Guards × String)) {run : Run}, Renames.Under c run →
      c'.runsFrom bound run events = c.runsFrom bound run events := by
    intro events
    induction events with
    | nil => exact fun _ => rfl
    | cons e rest ih =>
      intro run hu
      obtain ⟨h1, h2⟩ := R.step_eq hwf hent happ hu e.1 bound e.2
      simp only [runsFrom, h1, ih h2]
  obtain ⟨h1, h2⟩ := R.macrostepAux_eq hwf hent happ g bound (bound + 2) Renames.firstEntry_under
  have h1 : c'.start g bound = c.start g bound := by
    unfold start macrostep
    rw [R.firstEntry_eq hwf hent, h1]
  rw [Chart.runs, Chart.runs, h1, from_ events (run := c.start g bound) h2]

/-- So it does on a chart that is `Chart.HistorySeparated`. -/
theorem runs (hwf : c.WF) (hsep : c.HistorySeparated) (g : Guards) (bound : Nat)
    (events : List (Guards × String)) : c'.runs g bound events = c.runs g bound events :=
  R.runs_of_apart hwf hsep.entry (hsep.meetsApart c hwf) g bound events

end Relisted

/-! ## A chart with its lists in another order -/

/-- The chart `c` with each list that names states put in the order of
`place`. -/
def listedBy (c : Chart) (place : Nat → Nat) : Chart :=
  let sort (l : List Nat) : List Nat := l.mergeSort (fun a b => place a ≤ place b)
  { c with
    initial := sort c.initial
    states := c.states.map fun s =>
      { s with
        initial := sort s.initial
        historyDefault := s.historyDefault.map fun
          | .written ts rs => .written (sort ts) rs
          | .parentsDefault => .parentsDefault }
    transitions := c.transitions.map fun t => { t with targets := sort t.targets } }

theorem listedBy_relisted (c : Chart) (place : Nat → Nat) : c.Relisted (c.listedBy place) := by
  let sort (l : List Nat) : List Nat := l.mergeSort (fun a b => place a ≤ place b)
  have hsort : ∀ l, SameSet (sort l) l := fun l x => (List.mergeSort_perm l _).mem_iff
  have hst : ∀ s, (c.listedBy place).st s =
      { c.st s with
        initial := sort (c.st s).initial
        historyDefault := (c.st s).historyDefault.map fun
          | .written ts rs => .written (sort ts) rs
          | .parentsDefault => .parentsDefault } := fun s => by
    by_cases h : s < c.states.size
    · simp [listedBy, st, Array.getD, h, sort]
    · simp [listedBy, st, Array.getD, h, default, instInhabitedState.default, sort]
  have htr : ∀ t, (c.listedBy place).tr t =
      { c.tr t with targets := sort (c.tr t).targets } := fun t => by
    by_cases h : t < c.transitions.size
    · simp [listedBy, tr, Array.getD, h, sort]
    · simp [listedBy, tr, Array.getD, h, default, instInhabitedTransition.default, sort]
  have hin : ∀ s, SameSet ((c.listedBy place).st s).initial (c.st s).initial := fun s => by
    rw [hst]
    exact hsort _
  have hkind : (c.listedBy place).kind = c.kind := funext fun s => by rw [kind, hst]; rfl
  have hpar : (c.listedBy place).parent = c.parent := funext fun s => by rw [parent, hst]; rfl
  have hhist : (c.listedBy place).isHistory = c.isHistory :=
    funext fun s => by simp only [isHistory, hkind]
  have hchildren : (c.listedBy place).childStates = c.childStates := funext fun s => by
    simp only [childStates, hhist, hst]
  have hdef : ∀ h, SameSet ((c.listedBy place).parentsDefault h) (c.parentsDefault h) := fun h => by
    unfold parentsDefault
    rw [hpar]
    cases c.parent h with
    | none => exact .refl _
    | some p =>
      simp only [isParallel, hkind, hchildren, hhist, (hin p).any]
      by_cases h1 : (c.kind p == .parallel) = true
      · simp only [h1, ite_true]
        exact .refl _
      · by_cases h2 : (c.st p).initial.any c.isHistory = true
        · simp only [h1, h2, ite_true]
          exact .refl _
        · simp only [h1, h2]
          exact hin p
  refine ⟨by simp [listedBy, size], fun s => by rw [hst], fun t => by rw [htr], hsort _, hin,
    fun s => ?_, fun s => ?_, fun t => by rw [htr]; exact hsort _⟩
  all_goals
    unfold historyDefault
    rw [hst]
    rcases (c.st s).historyDefault with _ | (_ | _)
  · exact hdef s
  · exact hsort _
  · exact hdef s
  all_goals rfl

end Chart
end ScxmlCore
