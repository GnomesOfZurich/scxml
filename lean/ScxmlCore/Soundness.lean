import ScxmlCore.Search

/-!
# The closure never omits a state some run enters

On a well-formed chart, every state of every configuration a run of the
model reaches is in the six-clause closure, whatever the external events and
whatever guards hold. So the validator, which reports the states outside the
closure, never reports a state some run enters.

The proof is an invariant of runs: every state of the configuration is in
the closure, and so is every state the history record holds. The first entry
keeps it, as the chart's `initial` list is clause 1. A microstep keeps it:

- the transitions it takes belong to an active atomic state or one of its
  ancestors (clause 5), so their targets are in the closure (clause 2);
- the history record only ever holds states of the configuration;
- each state the entry adds is a target, a state the record restores, the
  default of a history state (clause 6, with the parent's default entry by
  clauses 5 and 3), a default entry (clause 3), a region (clause 4) or an
  ancestor of one of these (clause 5);
- the exit only removes states.

The main results are `Chart.enters_inClosure` for every pair some run
reaches, microstep by microstep, `Chart.runs_inClosure` for the runs
`Chart.runs` computes, and `Chart.not_mem_unreachable` for the validator's
report.
-/

namespace ScxmlCore
namespace Chart

variable (c : Chart)

/-! ## The invariant -/

/-- Every state the entry adds so far is in the closure. -/
def EntryOk (e : Entering) : Prop := ∀ x ∈ e.states, c.InClosure x

/-- Every state the history record holds is in the closure. -/
def RecordOk (r : Record) : Prop := ∀ p ∈ r, ∀ x ∈ p.2, c.InClosure x

/-- The invariant of a run: its configuration, its history record and every
state its microsteps entered are in the closure. -/
structure RunOk (run : Run) : Prop where
  config : ∀ x ∈ run.config, c.InClosure x
  history : c.RecordOk run.history
  trace : ∀ m ∈ run.trace, ∀ x ∈ m.entered, c.InClosure x

/-- Each transition of the list belongs to a state of the closure. -/
def Sourced (ts : List Nat) : Prop := ∀ i ∈ ts, ∃ a, c.InClosure a ∧ i ∈ (c.st a).transitions

/-! ## The history record -/

theorem restores_ok {r : Record} (hr : c.RecordOk r) {h : Nat} {held : List Nat}
    (he : r.restores h = some held) : ∀ x ∈ held, c.InClosure x := by
  unfold Record.restores at he
  cases hg : r.get? h with
  | none => simp [hg] at he
  | some l =>
    cases l with
    | nil => simp [hg] at he
    | cons y ys =>
      simp only [hg, Option.some.injEq] at he
      subst he
      unfold Record.get? at hg
      cases hf : r.find? (fun e => e.1 == h) with
      | none => simp [hf] at hg
      | some e =>
        have h2 : e.2 = y :: ys := by simpa [hf] using hg
        intro x hx
        exact hr e (List.mem_of_find?_eq_some hf) x (by rw [h2]; exact hx)

theorem set_ok {r : Record} (hr : c.RecordOk r) (h : Nat) {v : List Nat}
    (hv : ∀ x ∈ v, c.InClosure x) : c.RecordOk (r.set h v) := by
  intro p hp
  rcases Record.mem_set r hp with hp | hp
  · subst hp
    exact hv
  · exact hr p hp

theorem mem_recordOf {cfg : List Nat} {s h x : Nat} (hx : x ∈ c.recordOf cfg s h) : x ∈ cfg := by
  unfold recordOf at hx
  split at hx <;> exact (List.mem_filter.1 hx).1

theorem recordExits_ok {cfg : List Nat} (hcfg : ∀ x ∈ cfg, c.InClosure x) {r : Record}
    (hr : c.RecordOk r) (order : List Nat) : c.RecordOk (c.recordExits cfg r order) := by
  unfold recordExits
  refine foldl_inv c.RecordOk hr ?_
  intro r s _ hr
  refine foldl_inv c.RecordOk hr ?_
  intro r h _ hr
  exact c.set_ok hr h (fun x hx => hcfg x (c.mem_recordOf hx))

/-! ## Entry -/

/-- The default of a history state of the closure lies in the closure: the
targets it writes by clause 6; else its parent's default entry, by clauses 5
and 3, a region of a parallel parent by clause 4, and the parent's first
child when that entry names a history state by clause 6 made at the
parent. -/
theorem historyDefault_ok (hwf : c.WF) {h x : Nat} (hh : c.InClosure h)
    (hhist : c.isHistory h = true) (hx : x ∈ (c.historyDefault h).1) : c.InClosure x := by
  have hlt := InClosure.lt_size c hwf hh
  unfold historyDefault at hx
  split at hx
  · rename_i ts rs hd
    exact .written hh (by unfold writtenTargets; simp only [hd]; exact hx)
  · rename_i hd
    have hbare : c.bareHistory h = true := by
      unfold bareHistory
      rw [hhist, Bool.true_and]
      split
      · rename_i ts rs hd'
        exact (hd ts rs hd').elim
      · rfl
    unfold parentsDefault at hx
    split at hx
    · simp at hx
    · rename_i p hp
      have hpc : c.InClosure p := .parent hh hp
      split at hx
      · exact .region hpc ‹_› hx
      · rename_i hnp
        have hcomp := c.parent_compound hwf hlt hp (by simpa using hnp)
        dsimp only at hx
        split at hx
        · rename_i hany
          have hmem := (c.parent_facts hwf hlt hp).2.2
          have hsub : c.substitution p = some x := by
            unfold substitution
            rw [ite_eq_left]
            · unfold firstChild
              cases hcs : c.childStates p with
              | nil =>
                rw [hcs] at hx
                simp at hx
              | cons y ys =>
                rw [hcs] at hx
                simp at hx
                simp [hx]
            · simp only [Bool.and_eq_true]
              exact ⟨hany, List.any_eq_true.2 ⟨h, hmem, hbare⟩⟩
          exact .substituted hpc hcomp hsub
        · exact .defaultEntry hpc hcomp hx

theorem addOrd_fold_ok {acc l : List Nat} (hacc : ∀ x ∈ acc, c.InClosure x)
    (hl : ∀ x ∈ l, c.InClosure x) : ∀ x ∈ l.foldl addOrd acc, c.InClosure x := by
  refine foldl_inv (fun acc => ∀ x ∈ acc, c.InClosure x) hacc ?_
  intro acc y hy hacc x hx
  rcases mem_addOrd hx with hx | hx
  · exact hacc x hx
  · subst hx
    exact hl _ hy

theorem effTargetsAux_ok (hwf : c.WF) {r : Record} (hr : c.RecordOk r) :
    ∀ (fuel : Nat) (seen ts : List Nat), (∀ x ∈ ts, c.InClosure x) →
      ∀ y ∈ c.effTargetsAux r fuel seen ts, c.InClosure y
  | 0, _, _, _ => by
    intro y hy
    simp [effTargetsAux] at hy
  | fuel + 1, seen, ts, hts => by
    rw [effTargetsAux]
    refine foldl_inv (fun acc => ∀ x ∈ acc, c.InClosure x) (by simp) ?_
    intro acc s hs hacc
    split
    · rename_i hhist
      split
      · exact hacc
      · split
        · rename_i held hheld
          exact c.addOrd_fold_ok hacc (c.restores_ok hr hheld)
        · exact c.addOrd_fold_ok hacc (effTargetsAux_ok hwf hr fuel _ _
            (fun x hx => c.historyDefault_ok hwf (hts s hs) hhist hx))
    · intro x hx
      rcases mem_addOrd hx with hx | hx
      · exact hacc x hx
      · subst hx
        exact hts _ hs

theorem effTargets_ok (hwf : c.WF) {r : Record} (hr : c.RecordOk r) {ts : List Nat}
    (hts : ∀ x ∈ ts, c.InClosure x) : ∀ y ∈ c.effTargets r ts, c.InClosure y :=
  c.effTargetsAux_ok hwf hr _ _ _ hts

theorem entry_ok (hwf : c.WF) {r : Record} (hr : c.RecordOk r) (dom : Dom) : ∀ fuel : Nat,
    (∀ s e, c.InClosure s → c.EntryOk e → c.EntryOk (c.addDesc r dom fuel s e)) ∧
    (∀ s stop e, c.InClosure s → c.EntryOk e → c.EntryOk (c.addAnc r dom fuel s stop e))
  | 0 => ⟨fun _ _ _ he => by rw [addDesc]; exact he,
          fun _ _ _ _ he => by rw [addAnc]; exact he⟩
  | fuel + 1 => by
    obtain ⟨ihD, ihA⟩ := entry_ok hwf hr dom fuel
    have hpar : ∀ a e, c.InClosure a → c.isParallel a = true → c.EntryOk e →
        c.EntryOk ((c.childStates a).foldl (fun e ch =>
          if e.states.any (fun x => c.isDescendant x ch) then e
          else c.addDesc r dom fuel ch e) e) := by
      intro a e ha hp he
      refine foldl_inv c.EntryOk he ?_
      intro e ch hch he
      split
      · exact he
      · exact ihD ch e (.region ha hp hch) he
    refine ⟨?_, ?_⟩
    · intro s e hs he
      rw [addDesc]
      split
      · exact he
      · dsimp only
        have he1 : c.EntryOk { e with states := ins s e.states } := by
          intro x hx
          rcases mem_ins.1 hx with hx | hx
          · subst hx
            exact hs
          · exact he x hx
        split
        · rename_i hc
          have hini : ∀ x ∈ c.effTargets r (c.st s).initial, c.InClosure x :=
            c.effTargets_ok hwf hr (fun x hx => .defaultEntry hs hc hx)
          refine foldl_inv c.EntryOk ?_ ?_
          · refine foldl_inv c.EntryOk he1 ?_
            intro e x hx he
            exact ihD x e (hini x hx) he
          · intro e x hx he
            exact ihA x _ e (hini x hx) he
        · split
          · exact hpar s _ hs ‹_› he1
          · exact he1
    · intro s stop e hs he
      rw [addAnc]
      refine foldl_inv c.EntryOk he ?_
      intro e a ha he
      have hac : c.InClosure a :=
        c.ancestors_inClosure hs (c.mem_ancestors_of_mem_ancestorsWithin ha)
      have he1 : c.EntryOk { e with states := ins a e.states } := by
        intro x hx
        rcases mem_ins.1 hx with hx | hx
        · subst hx
          exact hac
        · exact he x hx
      dsimp only
      split
      · exact hpar a _ hac ‹_› he1
      · exact he1

theorem entrySet_ok (hwf : c.WF) {r : Record} (hr : c.RecordOk r)
    (ts : List (Transition × Dom)) (hts : ∀ p ∈ ts, ∀ x ∈ p.1.targets, c.InClosure x) :
    c.EntryOk (c.entrySet r ts) := by
  unfold entrySet
  refine foldl_inv c.EntryOk (by intro x hx; cases hx) ?_
  intro e p hp he
  obtain ⟨t, dom⟩ := p
  have ht := c.effTargets_ok hwf hr (hts _ hp)
  dsimp only
  refine foldl_inv c.EntryOk ?_ ?_
  · refine foldl_inv c.EntryOk (show c.EntryOk { e with historyContent := _ } from he) ?_
    intro e x hx he
    exact (c.entry_ok hwf hr dom _).1 x e (ht x hx) he
  · intro e x hx he
    exact (c.entry_ok hwf hr dom _).2 x dom e (ht x hx) he

/-! ## Exit, entry and the microstep -/

theorem exitStates_ok {run : Run} (h : c.RunOk run) (exit : List Nat) :
    c.RunOk (c.exitStates run exit) := by
  unfold exitStates
  dsimp only
  refine foldl_inv c.RunOk ⟨h.config, c.recordExits_ok h.config h.history _, h.trace⟩ ?_
  intro run s _ hrun
  exact ⟨fun x hx => hrun.config x (List.mem_of_mem_erase hx), hrun.history, hrun.trace⟩

theorem enterStates_ok {run : Run} (h : c.RunOk run) {e : Entering} (he : c.EntryOk e) :
    c.RunOk (c.enterStates run e) := by
  unfold enterStates
  refine foldl_inv c.RunOk (show c.RunOk { run with outOfFuel := run.outOfFuel || e.outOfFuel }
    from ⟨h.config, h.history, h.trace⟩) ?_
  intro run s hs hrun
  have hcfg : ∀ x ∈ ins s run.config, c.InClosure x := by
    intro x hx
    rcases mem_ins.1 hx with hx | hx
    · subst hx
      exact he _ hs
    · exact hrun.config x hx
  dsimp only
  split
  · split
    · exact ⟨hcfg, hrun.history, hrun.trace⟩
    · exact ⟨hcfg, hrun.history, hrun.trace⟩
  · exact ⟨hcfg, hrun.history, hrun.trace⟩

theorem finish_ok {R : Run} {E : Entering} (hR : c.RunOk R) (hE : c.EntryOk E) (n : Nat)
    (mi : Micro) (hmi : mi.entered = E.states) :
    c.RunOk { c.enterStates R E with microsteps := n,
                                     trace := (c.enterStates R E).trace ++ [mi] } := by
  have h3 := c.enterStates_ok hR hE
  refine ⟨h3.config, h3.history, ?_⟩
  intro m hm x hx
  rcases List.mem_append.1 hm with hm | hm
  · exact h3.trace m hm x hx
  · rw [List.mem_singleton] at hm
    subst hm
    rw [hmi] at hx
    exact hE x hx

theorem microstepCore_ok (hwf : c.WF) {run : Run} (h : c.RunOk run) (ev : Option String)
    {ts : List Nat} (hts : c.Sourced ts) : c.RunOk (c.microstepCore run ev ts) := by
  have h1 := c.exitStates_ok h (c.exitSet run.config run.history (ts.map c.tr))
  unfold microstepCore
  dsimp only
  refine c.finish_ok ?hR ?hE _ _ ?hmi
  case hR => exact ⟨h1.config, h1.history, h1.trace⟩
  case hmi => rfl
  refine c.entrySet_ok hwf h1.history _ ?_
  intro p hp x hx
  rw [List.mem_filterMap] at hp
  obtain ⟨t, ht, hf⟩ := hp
  have hxt : x ∈ t.targets := by
    split at hf
    · simp at hf
    · rw [Option.map_eq_some_iff] at hf
      obtain ⟨d, _, hd⟩ := hf
      subst hd
      exact hx
  rw [List.mem_map] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  obtain ⟨a, ha, hai⟩ := hts i hi
  exact .target ha hai hxt

theorem microstep_ok (hwf : c.WF) (bound : Nat) {run : Run} (h : c.RunOk run)
    (ev : Option String) {ts : List Nat} (hts : c.Sourced ts) :
    c.RunOk (c.microstep bound run ev ts) := by
  unfold microstep
  split
  · exact ⟨h.config, h.history, h.trace⟩
  · exact c.microstepCore_ok hwf h ev hts

/-! ## Selection -/

theorem mem_removeConflicting {cfg : List Nat} {r : Record} {ts : List Nat} :
    ∀ i ∈ c.removeConflicting cfg r ts, i ∈ ts := by
  unfold removeConflicting
  refine foldl_inv (fun kept => ∀ i ∈ kept, i ∈ ts) (by intro i hi; cases hi) ?_
  intro kept t1 ht1 hk
  split
  · exact hk
  · intro i hi
    rw [List.mem_append, List.mem_filter, List.mem_singleton] at hi
    rcases hi with hi | hi
    · exact hk i hi.1
    · subst hi
      exact ht1

theorem mem_enabled {g : Guards} {cfg : List Nat} {ev : Option String} :
    ∀ i ∈ c.enabled g cfg ev, ∃ s ∈ cfg, c.firstEnabled g ev s = some i := by
  unfold enabled
  refine foldl_inv (fun acc => ∀ i ∈ acc, ∃ s ∈ cfg, c.firstEnabled g ev s = some i)
    (by intro i hi; cases hi) ?_
  intro acc s hs hacc
  split
  · rename_i t ht
    intro i hi
    rcases mem_addOrd hi with hi | hi
    · exact hacc i hi
    · subst hi
      exact ⟨s, (List.mem_filter.1 hs).1, ht⟩
  · exact hacc

theorem firstEnabled_source {g : Guards} {ev : Option String} {s i : Nat}
    (h : c.firstEnabled g ev s = some i) :
    ∃ a ∈ s :: c.ancestors s, i ∈ (c.st a).transitions := by
  unfold firstEnabled at h
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨a, ha, List.mem_of_find?_eq_some hf⟩

/-- The transitions the selection gives belong to states of the closure,
when the configuration lies in it. -/
theorem select_sourced {g : Guards} {cfg : List Nat} {r : Record} {ev : Option String}
    (hcfg : ∀ x ∈ cfg, c.InClosure x) : c.Sourced (c.select g cfg r ev) := by
  intro i hi
  unfold select at hi
  obtain ⟨s, hs, hf⟩ := c.mem_enabled i (c.mem_removeConflicting i hi)
  obtain ⟨a, ha, hai⟩ := c.firstEnabled_source hf
  refine ⟨a, ?_, hai⟩
  rcases List.mem_cons.1 ha with ha | ha
  · subst ha
    exact hcfg _ hs
  · exact c.ancestors_inClosure (hcfg s hs) ha

/-! ## Macrosteps and runs -/

theorem nextInternal_eq {g : Guards} {cfg : List Nat} {r : Record} :
    ∀ (q : List String) {ts : List Nat} {e : String} {rest : List String},
      c.nextInternal g cfg r q = some (ts, e, rest) → ts = c.select g cfg r (some e)
  | [], _, _, _, h => by simp [nextInternal] at h
  | e' :: q, ts, e, rest, h => by
    simp only [nextInternal] at h
    cases hs : c.select g cfg r (some e') with
    | nil =>
      rw [hs] at h
      exact nextInternal_eq q h
    | cons t ts' =>
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, _⟩ := h
      subst h1
      subst h2
      exact hs.symm

theorem macrostepAux_ok (hwf : c.WF) (g : Guards) (bound : Nat) :
    ∀ (fuel : Nat) (run : Run), c.RunOk run → c.RunOk (c.macrostepAux g bound fuel run)
  | 0, run, h => by
    rw [macrostepAux]
    exact ⟨h.config, h.history, h.trace⟩
  | fuel + 1, run, h => by
    rw [macrostepAux]
    split
    · exact h
    · cases hs : c.select g run.config run.history none with
      | nil =>
        cases hn : c.nextInternal g run.config run.history run.queue with
        | none => exact ⟨h.config, h.history, h.trace⟩
        | some v =>
          obtain ⟨ts, e, rest⟩ := v
          have h' : c.RunOk { run with queue := rest } := ⟨h.config, h.history, h.trace⟩
          have hts : c.Sourced ts := by
            rw [c.nextInternal_eq _ hn]
            exact c.select_sourced h.config
          dsimp only
          exact macrostepAux_ok hwf g bound fuel _ (c.microstep_ok hwf bound h' (some e) hts)
      | cons t ts =>
        have hts : c.Sourced (t :: ts) := by
          rw [← hs]
          exact c.select_sourced h.config
        dsimp only
        exact macrostepAux_ok hwf g bound fuel _ (c.microstep_ok hwf bound h none hts)

theorem macrostep_ok (hwf : c.WF) (g : Guards) (bound : Nat) {run : Run} (h : c.RunOk run) :
    c.RunOk (c.macrostep g bound run) :=
  c.macrostepAux_ok hwf g bound _ run h

theorem firstEntry_ok (hwf : c.WF) : c.RunOk c.firstEntry := by
  unfold firstEntry
  dsimp only
  have h0 : c.RunOk { config := [], history := [] } :=
    ⟨(by intro x hx; cases hx), (by intro p hp; cases hp), (by intro m hm; cases hm)⟩
  refine c.enterStates_ok h0 (c.entrySet_ok hwf (by intro p hp; cases hp) _ ?_)
  intro p hp x hx
  rw [List.mem_singleton] at hp
  subst hp
  exact .initial hx

theorem start_ok (hwf : c.WF) (g : Guards) (bound : Nat) : c.RunOk (c.start g bound) :=
  c.macrostep_ok hwf g bound (c.firstEntry_ok hwf)

theorem ofPair_ok {p : Pair} (hcfg : ∀ x ∈ p.config, c.InClosure x)
    (hr : c.RecordOk p.history) : c.RunOk (Run.ofPair p) :=
  ⟨hcfg, hr, by intro m hm; cases hm⟩

theorem step_ok (hwf : c.WF) (g : Guards) (bound : Nat) {p : Pair}
    (hcfg : ∀ x ∈ p.config, c.InClosure x) (hr : c.RecordOk p.history) (ev : String) :
    c.RunOk (c.step g bound p ev) := by
  have h0 := c.ofPair_ok hcfg hr
  unfold step
  dsimp only
  split
  · exact ⟨h0.config, h0.history, h0.trace⟩
  · apply c.macrostep_ok hwf
    cases hs : c.select g p.config p.history (some ev) with
    | nil => exact h0
    | cons t ts =>
      exact c.microstep_ok hwf bound h0 _ (by rw [← hs]; exact c.select_sourced hcfg)

theorem runsFrom_ok (hwf : c.WF) (bound : Nat) :
    ∀ (events : List (Guards × String)) (run : Run), c.RunOk run →
      ∀ r ∈ c.runsFrom bound run events, c.RunOk r
  | [], _, _ => by
    intro r hr
    cases hr
  | (g, ev) :: rest, run, h => by
    have hn := c.step_ok hwf g bound (p := run.pair) h.config h.history ev
    intro r hr
    rw [runsFrom, List.mem_cons] at hr
    rcases hr with hr | hr
    · subst hr
      exact hn
    · exact runsFrom_ok hwf bound rest _ hn r hr

theorem reaches_ok (hwf : c.WF) {p : Pair} (h : c.Reaches p) :
    (∀ x ∈ p.config, c.InClosure x) ∧ c.RecordOk p.history := by
  induction h with
  | first =>
    have h0 := c.firstEntry_ok hwf
    exact ⟨h0.config, h0.history⟩
  | @micro p g ev _ _ _ ih =>
    have h1 := c.microstepCore_ok hwf (c.ofPair_ok ih.1 ih.2) ev
      (c.select_sourced (g := g) (r := p.history) (ev := ev) ih.1)
    exact ⟨h1.config, h1.history⟩

/-! ## The results -/

/-- **Soundness of the closure.** On a well-formed chart, every state some
run enters, in any configuration a run reaches microstep by microstep for
any external events and any guards, is in the six-clause closure. -/
theorem enters_inClosure (hwf : c.WF) {s : Nat} (h : c.Enters s) : c.InClosure s := by
  obtain ⟨p, hp, hs⟩ := h
  exact (c.reaches_ok hwf hp).1 s hs

/-- **Soundness for the runs the model computes.** For a well-formed chart,
any guards at the start, any bound on microsteps and any list of external
events each with the guards for its macrostep, every macrostep of the run
ends in a configuration within the closure, and every state each of its
microsteps enters is in the closure. A configuration within a macrostep is
the one before a microstep less what it exits, with what it enters, so every
configuration the run passes through lies in the closure. -/
theorem runs_inClosure (hwf : c.WF) (g : Guards) (bound : Nat)
    (events : List (Guards × String)) :
    ∀ r ∈ c.runs g bound events,
      (∀ s ∈ r.config, c.InClosure s) ∧ ∀ m ∈ r.trace, ∀ s ∈ m.entered, c.InClosure s := by
  intro r hr
  have hok : c.RunOk r := by
    rcases List.mem_cons.1 hr with hr | hr
    · subst hr
      exact c.start_ok hwf g bound
    · exact c.runsFrom_ok hwf bound events _ (c.start_ok hwf g bound) r hr
  exact ⟨hok.config, hok.trace⟩

/-- The validator never reports as unreachable a state some run enters. -/
theorem not_mem_unreachable (hwf : c.WF) {s : Nat} (h : c.Enters s) : s ∉ c.unreachable := by
  intro hu
  have hc : s ∈ c.closure := (c.mem_closure_iff hwf).2 (c.enters_inClosure hwf h)
  unfold unreachable at hu
  rw [List.mem_filter] at hu
  simp [hc] at hu

end Chart
end ScxmlCore
