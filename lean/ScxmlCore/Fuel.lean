import ScxmlCore.Entry

/-!
# The fuel suffices

Lean requires every function to end, so the model passes fuel where the
standard recurses or loops without a bound, and says when it runs out. On a
chart that `Chart.WF` admits it never does:

- `Chart.fuelShort_eq_false`: neither the walks through history defaults nor
  the test for final states runs short;
- `Chart.entrySet_outOfFuel`: no entry runs out, for any transitions and for
  every record a run can hold;
- `Chart.runs_outOfFuel`: no run runs out, for any events, guards and bound
  on microsteps, the macrostep's own fuel included.

The entry recurses from a state to states below it, whose positions are
greater, so twice the number of positions left bounds its depth. Only the
record could lead elsewhere, and a record holds states below the history
state's parent alone (`Chart.RecordBelow`), whatever configuration it was
taken from. So nothing here needs the configurations to be legal, nor
`Chart.HistorySeparated`.
-/

namespace ScxmlCore

namespace Chart

variable (c : Chart)

/-! ## The walks that depend on the chart alone -/

theorem effTargetsShort_eq_false (hwf : c.WF) : ∀ {fuel : Nat} {seen ts : List Nat},
    c.Call fuel seen ts → c.effTargetsShort fuel seen ts = false
  | 0, _, _, h => by obtain ⟨f, hf⟩ := h.pos c hwf; cases hf
  | f + 1, seen, ts, h => by
    simp only [effTargetsShort, List.any_eq_false, Bool.and_eq_true, not_and]
    rintro x hx ⟨hh, -⟩
    simp [effTargetsShort_eq_false hwf (h.next c hwf hx hh)]

theorem inFinalShort_eq_false (hwf : c.WF) : ∀ {fuel s : Nat}, c.size - s < fuel →
    c.inFinalShort fuel s = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, s, h => by
    simp only [inFinalShort, Bool.and_eq_false_iff, List.any_eq_false]
    refine Or.inr fun x hx => ?_
    have hp := ((c.mem_childStates_iff hwf).1 hx).1
    have := c.parent_lt hwf hp
    have := c.lt_size_of_parent hp
    simp [inFinalShort_eq_false hwf (fuel := f) (s := x) (by omega)]

/-- **The fuel that depends on the chart alone never runs short.** -/
theorem fuelShort_eq_false (hwf : c.WF) : c.fuelShort = false := by
  simp only [fuelShort, Bool.or_eq_false_iff, List.any_eq_false, List.mem_range]
  refine ⟨⟨c.effTargetsShort_eq_false hwf (Call.top c hwf fun x hx => c.initial_lt hwf hx),
    fun i hi => ?_⟩, fun s _ => ?_⟩
  · have htl := hwf.2.2 i hi
    simp only [transitionOk, Bool.and_eq_true] at htl
    simp [c.effTargetsShort_eq_false hwf
      (Call.top c hwf fun x hx => c.targetList_lt htl.2 hx), histFuel]
  · simp [c.inFinalShort_eq_false hwf (fuel := c.size + 1) (s := s) (by omega)]

/-- Where `inFinalShort` is false, more fuel does not change the test for
final states. -/
theorem inFinalAux_succ (cfg : List Nat) : ∀ {fuel s : Nat}, c.inFinalShort fuel s = false →
    c.inFinalAux cfg (fuel + 1) s = c.inFinalAux cfg fuel s
  | 0, _, h => by simp [inFinalShort] at h
  | f + 1, s, h => by
    rw [inFinalAux, inFinalAux]
    split
    · rfl
    · split
      · simp_all only [inFinalShort, Bool.not_false, Bool.true_and, List.any_eq_false,
          Bool.not_eq_true]
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        exact forall₂_congr fun x hx => by rw [inFinalAux_succ cfg (h x hx)]
      · rfl

/-! ## The entry -/

/-- What the record restores for a history state lies below its parent. -/
def RecordBelow (r : Record) : Prop :=
  ∀ h p v, c.parent h = some p → r.restores h = some v → ∀ y ∈ v, c.isDescendant y p = true

theorem recordBelow_nil : c.RecordBelow [] := by
  intro h p v _ hv
  simp [Record.restores, Record.get?] at hv

theorem recordExits_below (hwf : c.WF) (cfg : List Nat) {r : Record} (hr : c.RecordBelow r)
    (order : List Nat) : c.RecordBelow (c.recordExits cfg r order) := by
  intro h p v hp hv y hy
  rcases c.recordExits_some hwf hv with ⟨-, q, hq, -, rfl⟩ | hv
  · rw [hp] at hq
    cases hq
    have := (c.mem_recordOf_iff.1 hy).2
    split at this
    · exact this.2
    · exact c.isDescendant_of_parent hwf this
  · exact hr h p v hp hv y hy

/-- What a target below `s` stands for lies below `s`. -/
theorem Eff.desc (hwf : c.WF) {r : Record} (hr : c.RecordBelow r) {x y : Nat}
    (h : c.Eff r x y) : ∀ {s : Nat}, c.isDescendant x s = true → c.isDescendant y s = true := by
  induction h with
  | state => exact fun hx => hx
  | held hh hv hy =>
    intro s hx
    obtain ⟨p, hp, -, hu⟩ := c.isDescendant_iff_parent.1 hx
    exact c.desc_of_desc_under (hr _ p _ hp hv _ hy) hu
  | default hh _ hz _ ih =>
    intro s hx
    obtain ⟨p, hp, -, hu⟩ := c.isDescendant_iff_parent.1 hx
    exact c.desc_of_desc_under
      (ih ((c.historyDefault_facts hwf (c.lt_size_of_isHistory hh) hh hp).2.1 _ hz)) hu

/-- A fold of steps that keep the flag keeps it. -/
theorem foldl_outOfFuel {f : Entering → Nat → Entering} {l : List Nat}
    (hf : ∀ e, ∀ x ∈ l, (f e x).outOfFuel = e.outOfFuel) (e : Entering) :
    (l.foldl f e).outOfFuel = e.outOfFuel :=
  foldl_inv (fun e' => e'.outOfFuel = e.outOfFuel) rfl fun e' x hx he => (hf e' x hx).trans he

theorem mem_ancestorsWithin_below {x s a : Nat} {dom : Dom} (hx : c.isDescendant x s = true)
    (ha : a ∈ c.ancestorsWithin x (.state s) dom) : s < a := by
  have ha := (List.takeWhile_sublist _).subset ha
  have hsx : (s == x || c.isDescendant s x) = false := by
    have := c.lt_of_isDescendant hx
    simp only [c.not_desc_of_under (Or.inr hx), Bool.or_false, beq_eq_false_iff_ne]
    omega
  simp only [properAncestors, hsx, Bool.false_eq_true, ite_false] at ha
  exact ((takeWhile_ne_iff (c.ancestors_pairwise x) (c.isDescendant_iff.1 hx)).1 ha).2

theorem entry_outOfFuel (hwf : c.WF) {r : Record} (hr : c.RecordBelow r) (dom : Dom) :
    ∀ fuel : Nat,
      (∀ s e, 2 * (c.size - s) < fuel → (c.addDesc r dom fuel s e).outOfFuel = e.outOfFuel) ∧
      ∀ s stop e, 0 < fuel → (∀ a ∈ c.ancestorsWithin s stop dom, ∀ ch ∈ c.childStates a,
          2 * (c.size - ch) + 1 < fuel) →
        (c.addAnc r dom fuel s stop e).outOfFuel = e.outOfFuel
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.lt_irrefl _)⟩
  | f + 1 => by
    obtain ⟨ihD, ihA⟩ := entry_outOfFuel hwf hr dom f
    have regions : ∀ s (e : Entering), (∀ ch ∈ c.childStates s, 2 * (c.size - ch) < f) →
        ((c.childStates s).foldl (fun e ch =>
          if e.states.any (fun x => c.isDescendant x ch) then e
          else c.addDesc r dom f ch e) e).outOfFuel = e.outOfFuel := fun s e h =>
      foldl_outOfFuel (fun e ch hch => by
        split
        · rfl
        · exact ihD ch e (h ch hch)) e
    have child : ∀ {s ch}, ch ∈ c.childStates s → s < ch ∧ ch < c.size := fun hch =>
      have hp := ((c.mem_childStates_iff hwf).1 hch).1
      ⟨c.parent_lt hwf hp, c.lt_size_of_parent hp⟩
    refine ⟨fun s e hs => ?_, fun s stop e _ h => ?_⟩
    · rw [addDesc]
      split
      · rfl
      dsimp only
      split
      · rename_i hc
        have hsl : s < c.size := by
          by_cases hs : s < c.size
          · exact hs
          · simp [isCompound, kind, st, Array.getD, show ¬s < c.states.size from hs, default,
              instInhabitedState.default, instInhabitedKind.default] at hc
        obtain ⟨-, hini⟩ := c.compound_facts hwf hsl hc
        have below : ∀ x ∈ c.effTargets r (c.st s).initial, c.isDescendant x s = true :=
          fun x hx => by
            obtain ⟨z, hz, e⟩ := (c.mem_effTargets_iff hwf
              fun x hx => c.lt_size_of_isDescendant (hini x hx)).1 hx
            exact e.desc c hwf hr (hini z hz)
        rw [foldl_outOfFuel fun e x hx => ihA x _ e (by omega) fun a ha ch hch => ?_,
          foldl_outOfFuel fun e x hx => ihD x e ?_]
        · have := c.lt_of_isDescendant (below x hx)
          omega
        · have := c.mem_ancestorsWithin_below (below x hx) ha
          have := child hch
          omega
      · split
        · rw [regions]
          intro ch hch
          have := child hch
          omega
        · rfl
    · rw [addAnc]
      refine foldl_outOfFuel (fun e a ha => ?_) e
      dsimp only
      split
      · rw [regions]
        intro ch hch
        have := h a ha ch hch
        omega
      · rfl

/-- **No entry runs out of fuel**, for any transitions, when the record holds
for each history state states below its parent alone. -/
theorem entrySet_outOfFuel (hwf : c.WF) {r : Record} (hr : c.RecordBelow r)
    (ts : List (Transition × Dom)) : (c.entrySet r ts).outOfFuel = false := by
  have big : 2 * c.size + 1 < c.entryFuel := by
    have : c.size + 1 ≤ (c.size + 1) * (c.size + 1) := Nat.le_mul_of_pos_left _ (by omega)
    unfold entryFuel
    rw [Nat.mul_assoc]
    omega
  refine foldl_inv (fun e : Entering => e.outOfFuel = false) rfl fun e td _ he => ?_
  obtain ⟨hD, hA⟩ := c.entry_outOfFuel hwf hr td.2 c.entryFuel
  dsimp only
  rw [foldl_outOfFuel (fun (e : Entering) x _ => hA x _ e (by omega) fun _ _ ch _ => by omega),
    foldl_outOfFuel (fun (e : Entering) x _ => hD x e (by omega))]
  exact he

/-! ## The runs -/

/-- What a run keeps: it has not run out of fuel, and its record holds states
below the parents alone. -/
def FuelOk (run : Run) : Prop := run.outOfFuel = false ∧ c.RecordBelow run.history

theorem exitStates_fuelOk (hwf : c.WF) {run : Run} (h : c.FuelOk run) (exit : List Nat) :
    c.FuelOk (c.exitStates run exit) :=
  foldl_inv c.FuelOk ⟨h.1, c.recordExits_below hwf _ h.2 _⟩ fun _ _ _ h => h

theorem enterStates_fuelOk {run : Run} (h : c.FuelOk run) {e : Entering}
    (he : e.outOfFuel = false) : c.FuelOk (c.enterStates run e) := by
  refine foldl_inv c.FuelOk ⟨by simp [h.1, he], h.2⟩ fun run s _ h => ?_
  dsimp only
  split
  · split <;> exact h
  · exact h

theorem microstepCore_fuelOk (hwf : c.WF) {run : Run} (h : c.FuelOk run) (ev : Option String)
    (ts : List Nat) : c.FuelOk (c.microstepCore run ev ts) := by
  have h1 := c.exitStates_fuelOk hwf h (c.exitSet run.config run.history (ts.map c.tr))
  have h2 := c.enterStates_fuelOk (run := { c.exitStates run
      (c.exitSet run.config run.history (ts.map c.tr)) with
    queue := c.executeTransitionContent
      (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).queue ts }) h1
    (c.entrySet_outOfFuel hwf h1.2 ((ts.map c.tr).filterMap (fun t =>
      if t.targets.isEmpty then none else (c.domain run.history t).map (t, ·))))
  exact h2

theorem firstEntry_fuelOk (hwf : c.WF) : c.FuelOk c.firstEntry :=
  c.enterStates_fuelOk ⟨rfl, c.recordBelow_nil⟩ (c.entrySet_outOfFuel hwf c.recordBelow_nil _)

theorem enterStates_microsteps (run : Run) (e : Entering) :
    (c.enterStates run e).microsteps = run.microsteps := by
  refine foldl_inv (fun r : Run => r.microsteps = run.microsteps) rfl fun r s _ h => ?_
  dsimp only
  split
  · split <;> exact h
  · exact h

theorem microstepCore_microsteps (run : Run) (ev : Option String) (ts : List Nat) :
    (c.microstepCore run ev ts).microsteps = run.microsteps + 1 := by
  simp only [microstepCore, enterStates_microsteps]
  exact congrArg (· + 1) (foldl_inv (fun r : Run => r.microsteps = run.microsteps) rfl
    fun _ _ _ h => h)

/-- A microstep of a run within the bound leaves it within the bound, or
stops it, and takes one from what the bound leaves. -/
theorem microstep_fuel (hwf : c.WF) {bound : Nat} {run : Run} (h : c.FuelOk run)
    (ev : Option String) (ts : List Nat) : c.FuelOk (c.microstep bound run ev ts) ∧
      ((c.microstep bound run ev ts).running = true →
        (c.microstep bound run ev ts).microsteps = run.microsteps + 1 ∧
          run.microsteps < bound) := by
  unfold microstep
  split
  · exact ⟨h, fun h => by cases h⟩
  · exact ⟨c.microstepCore_fuelOk hwf h ev ts, fun _ =>
      ⟨c.microstepCore_microsteps run ev ts, by omega⟩⟩

theorem macrostepAux_fuelOk (hwf : c.WF) (g : Guards) (bound : Nat) : ∀ (fuel : Nat) (run : Run),
    c.FuelOk run → 0 < fuel →
      (run.running = true → run.microsteps ≤ bound ∧ bound + 2 ≤ fuel + run.microsteps) →
        c.FuelOk (c.macrostepAux g bound fuel run)
  | 0, _, _, h, _ => absurd h (Nat.lt_irrefl _)
  | f + 1, run, h, _, hb => by
    rw [macrostepAux]
    split
    · exact h
    rename_i hrun
    obtain ⟨h1, h2⟩ := hb (by simpa using hrun)
    have next : ∀ (run' : Run) (ev : Option String) (ts : List Nat), c.FuelOk run' →
        run'.microsteps = run.microsteps →
        c.FuelOk (c.macrostepAux g bound f (c.microstep bound run' ev ts)) :=
      fun run' ev ts h' hm => by
        obtain ⟨k1, k2⟩ := c.microstep_fuel hwf (bound := bound) h' ev ts
        exact macrostepAux_fuelOk hwf g bound f _ k1 (by omega) fun hr => by
          have := k2 hr
          omega
    split
    · split
      · exact h
      · exact next _ _ _ h rfl
    · exact next _ _ _ h rfl

theorem macrostep_fuelOk (hwf : c.WF) (g : Guards) {bound : Nat} {run : Run} (h : c.FuelOk run)
    (hm : run.running = true → run.microsteps ≤ bound) : c.FuelOk (c.macrostep g bound run) :=
  c.macrostepAux_fuelOk hwf g bound _ run h (by omega) fun hr => ⟨hm hr, by omega⟩

theorem start_fuelOk (hwf : c.WF) (g : Guards) (bound : Nat) : c.FuelOk (c.start g bound) :=
  c.macrostep_fuelOk hwf g (c.firstEntry_fuelOk hwf) fun _ => by
    simp [firstEntry, enterStates_microsteps]

theorem step_fuelOk (hwf : c.WF) (g : Guards) (bound : Nat) {p : Pair}
    (h : c.RecordBelow p.history) (ev : String) : c.FuelOk (c.step g bound p ev) := by
  have h0 : c.FuelOk (Run.ofPair p) := ⟨rfl, h⟩
  unfold step
  dsimp only
  split
  · exact h0
  · split
    · exact c.macrostep_fuelOk hwf g h0 fun _ => Nat.zero_le _
    · obtain ⟨k1, k2⟩ := c.microstep_fuel hwf (bound := bound) h0 (some ev)
        (c.select g p.config p.history (some ev))
      exact c.macrostep_fuelOk hwf g k1 fun hr => by
        have := k2 hr
        omega

/-- **No run runs out of fuel**, for any events, any guards and any bound on
the microsteps of a macrostep. -/
theorem runs_outOfFuel (hwf : c.WF) (g : Guards) (bound : Nat) (events : List (Guards × String)) :
    ∀ r ∈ c.runs g bound events, r.outOfFuel = false := by
  have from' : ∀ (events : List (Guards × String)) (run : Run), c.FuelOk run →
      ∀ r ∈ c.runsFrom bound run events, r.outOfFuel = false := by
    intro events
    induction events with
    | nil => intro run _ r hr; cases hr
    | cons ge rest ih =>
      intro run h r hr
      have hs := c.step_fuelOk hwf ge.1 bound (p := run.pair) h.2 ge.2
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hs.1
      · exact ih _ hs r hr
  intro r hr
  have h0 := c.start_fuelOk hwf g bound
  rcases List.mem_cons.1 hr with rfl | hr
  · exact h0.1
  · exact from' events _ h0 r hr

/-- Every record a run holds restores states below the parents alone. -/
theorem reaches_recordBelow (hwf : c.WF) {p : Pair} (h : c.Reaches p) :
    c.RecordBelow p.history := by
  induction h with
  | first => exact (c.firstEntry_fuelOk hwf).2
  | micro g ev _ _ _ ih => exact (c.microstepCore_fuelOk hwf (run := Run.ofPair _) ⟨rfl, ih⟩ ev _).2

end Chart
end ScxmlCore
