import ScxmlCore.Compose

/-!
# Whole runs seen inside a part

`Embeds.microstep_shadow` compares one microstep, whatever event takes it.
A macrostep also decides which event comes next, from the one internal queue
the whole chart shares, and it ends when nothing is left to take. So a whole
run of the composed chart is a run of a part only when the part hears nothing
the others raise (`Embeds.Quiet`). Then the queue holds the part's own events
in the part's order, with events between them that it does not hear.

`Embeds.runs_shadow` proves it for a chart that sits in another, and
`compose_runs` for the parts of a composed chart.
-/

namespace ScxmlCore

namespace Chart

/-- Whether some transition of the chart has a descriptor that matches the
event `e`. -/
def hears (c : Chart) (e : String) : Bool :=
  (List.range c.tsize).any (fun t => (c.tr t).descriptors.any (·.matches e))

/-- The events the state `s` raises itself: its `onentry`, `onexit` and
`<initial>` content, its default when it is a history state, and its done
event. -/
def says (c : Chart) (s : Nat) : List String :=
  (c.st s).onEntry ++ (c.st s).onExit ++ (c.st s).initialRaises ++ (c.historyDefault s).2 ++
    [c.doneEvent s]

/-- Every event the chart can raise. -/
def raised (c : Chart) : List String :=
  (List.range c.size).flatMap c.says ++ (List.range c.tsize).flatMap (fun t => (c.tr t).raises)

variable {c : Chart}

theorem select_unheard (hc : c.WF) {g : Guards} {cfg : List Nat} {r : Record} {e : String}
    (h : c.hears e = false) : c.select g cfg r (some e) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun t ht => ?_
  have ht := c.mem_removeConflicting t ht
  have htl := enabled_lt hc ht
  obtain ⟨s, -, hf⟩ := c.mem_enabled t ht
  obtain ⟨a, -, ha⟩ := List.exists_of_findSome?_eq_some hf
  have hm : (takes (some e) (c.tr t) && holds g (c.tr t)) = true :=
    List.find?_some (p := fun t => takes (some e) (c.tr t) && holds g (c.tr t)) ha
  simp only [hears, List.any_eq_false, List.mem_range] at h
  exact h t htl (Bool.and_eq_true_iff.1 hm).1

/-! ## The queue of one microstep -/

theorem exitStates_queue (run : Run) (exit : List Nat) : (c.exitStates run exit).queue =
    exit.reverse.foldl (fun q s => q ++ (c.st s).onExit) run.queue := by
  unfold exitStates
  dsimp only
  generalize c.recordExits run.config run.history exit.reverse = h
  generalize exit.reverse = l
  suffices ∀ (l : List Nat) (r : Run), (l.foldl (fun run s =>
      { run with queue := run.queue ++ (c.st s).onExit, config := run.config.erase s }) r).queue =
      l.foldl (fun q s => q ++ (c.st s).onExit) r.queue from this l _
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons s l ih => exact fun r => ih _

theorem exitStates_flags (run : Run) (exit : List Nat) :
    (c.exitStates run exit).running = run.running ∧
      (c.exitStates run exit).livelock = run.livelock :=
  foldl_inv (fun r : Run => r.running = run.running ∧ r.livelock = run.livelock) ⟨rfl, rfl⟩
    fun _ _ _ h => h

/-- One state of the fold `enterStates` makes. -/
def enterState (c : Chart) (e : Entering) (run : Run) (s : Nat) : Run :=
  let st := c.st s
  let cfg := ins s run.config
  let q := run.queue ++ st.onEntry
  let q := if e.defaultEntry.contains s then q ++ st.initialRaises else q
  let q := (e.historyContent.filter (fun h => c.parent h == some s)).foldl
    (fun q h => q ++ (c.historyDefault h).2) q
  let run := { run with config := cfg, queue := q }
  if c.isFinal s then
    (match c.parent s with
      | none => { run with running := false }
      | some p =>
        { run with queue := run.queue ++ (c.doneEvent p :: c.doneWalk cfg (c.ancestors p)) })
  else run

theorem enterStates_fold (run : Run) (e : Entering) : c.enterStates run e =
    e.states.foldl (enterState c e) { run with outOfFuel := run.outOfFuel || e.outOfFuel } := rfl

theorem enterState_config (e : Entering) (run : Run) (s : Nat) :
    (enterState c e run s).config = ins s run.config ∧
      (enterState c e run s).livelock = run.livelock ∧
      (enterState c e run s).running =
        (run.running && !((c.parent s).isNone && c.isFinal s)) := by
  unfold enterState
  dsimp only
  cases c.isFinal s
  · simp
  · cases c.parent s <;> simp

theorem halted_ins (cfg : List Nat) (s : Nat) :
    c.halted (ins s cfg) = (c.halted cfg || ((c.parent s).isNone && c.isFinal s)) := by
  rw [Bool.eq_iff_iff]
  simp only [halted, List.any_eq_true, mem_ins, Bool.or_eq_true]
  constructor
  · rintro ⟨x, rfl | hx, h⟩
    · exact Or.inr h
    · exact Or.inl ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | h)
    · exact ⟨x, Or.inr hx, h⟩
    · exact ⟨s, Or.inl rfl, h⟩

/-- A run runs on while no top-level final state is active. -/
theorem enterStates_running {run : Run} (h : run.running = !c.halted run.config) (e : Entering) :
    (c.enterStates run e).running = !c.halted (c.enterStates run e).config := by
  rw [enterStates_fold]
  refine foldl_inv (fun r : Run => r.running = !c.halted r.config) h fun r s _ hr => ?_
  obtain ⟨h1, -, h3⟩ := enterState_config (c := c) e r s
  rw [h1, h3, halted_ins, hr, Bool.not_or]

theorem enterStates_livelock (run : Run) (e : Entering) :
    (c.enterStates run e).livelock = run.livelock := by
  rw [enterStates_fold]
  exact foldl_inv (fun r : Run => r.livelock = run.livelock) rfl fun r s _ hr =>
    ((enterState_config (c := c) e r s).2.1).trans hr

theorem microstepCore_running {run : Run} (hn : run.config.Nodup)
    (h : c.halted run.config = false) (hr : run.running = true) (ev : Option String)
    (ts : List Nat) : (c.microstepCore run ev ts).running =
      !c.halted (c.microstepCore run ev ts).config := by
  refine enterStates_running (run := { c.exitStates run
    (c.exitSet run.config run.history (ts.map c.tr)) with queue := _ }) ?_ _
  show (c.exitStates run _).running = !c.halted (c.exitStates run _).config
  rw [(exitStates_flags run _).1, hr, eq_comm, Bool.not_eq_true']
  simp only [halted, List.any_eq_false] at h ⊢
  exact fun x hx => h x (((c.exitStates_config run _ hn).1 x).1 hx).1

theorem microstepCore_livelock (run : Run) (ev : Option String) (ts : List Nat) :
    (c.microstepCore run ev ts).livelock = run.livelock :=
  (enterStates_livelock _ _).trans (exitStates_flags run _).2

/-- What a microstep makes of a pair does not depend on the queue. -/
theorem microstepCore_pair {run : Run} (hs : run.config.Pairwise (· < ·)) (ev : Option String)
    (ts : List Nat) : (c.microstepCore run ev ts).pair =
      (c.microstepCore (Run.ofPair run.pair) ev ts).pair := by
  obtain ⟨f1, f2, f3⟩ := c.microstepCore_facts run ev ts
  obtain ⟨g1, g2, g3⟩ := c.microstepCore_facts (Run.ofPair run.pair) ev ts
  obtain ⟨x1, x2, x3⟩ := c.exitStates_config run
    (c.exitSet run.config run.history (ts.map c.tr)) (hs.imp Nat.ne_of_lt)
  obtain ⟨y1, y2, y3⟩ := c.exitStates_config (Run.ofPair run.pair)
    (c.exitSet run.config run.history (ts.map c.tr)) (hs.imp Nat.ne_of_lt)
  have hh : (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).history =
      (c.exitStates (Run.ofPair run.pair)
        (c.exitSet run.config run.history (ts.map c.tr))).history := x3.trans y3.symm
  have h1 : (c.microstepCore run ev ts).history =
      (c.microstepCore (Run.ofPair run.pair) ev ts).history := f1.trans (hh.trans g1.symm)
  have h2 : (c.microstepCore run ev ts).config =
      (c.microstepCore (Run.ofPair run.pair) ev ts).config := by
    refine sorted_ext (f3 (x2 hs)) (g3 (y2 hs)) fun x => ?_
    rw [f2, g2, hh]
    exact or_congr ((x1 x).trans (y1 x).symm) Iff.rfl
  exact Pair.mk.injEq .. |>.mpr ⟨h2, h1⟩

/-! ## Entries and exits come in document order -/

theorem union_pairwise {a : List Nat} (ha : a.Pairwise (· < ·)) (b : List Nat) :
    (union a b).Pairwise (· < ·) :=
  foldl_inv (fun l : List Nat => l.Pairwise (· < ·)) ha fun _ _ _ h => ins_pairwise h

/-- The states and the defaults of an entry are in document order. -/
def Entering.Ordered (e : Entering) : Prop :=
  e.states.Pairwise (· < ·) ∧ e.historyContent.Pairwise (· < ·)

theorem entry_ordered (r : Record) (d : Dom) : ∀ f : Nat,
    (∀ s e, Entering.Ordered e → Entering.Ordered (c.addDesc r d f s e)) ∧
    ∀ s stop e, Entering.Ordered e → Entering.Ordered (c.addAnc r d f s stop e)
  | 0 => ⟨fun _ _ h => h, fun _ _ _ h => h⟩
  | f + 1 => by
    obtain ⟨ihD, ihA⟩ := entry_ordered r d f
    have regions : ∀ s e, Entering.Ordered e →
        Entering.Ordered ((c.childStates s).foldl (fun e ch =>
          if e.states.any (fun x => c.isDescendant x ch) then e
          else c.addDesc r d f ch e) e) := fun s e h =>
      foldl_inv Entering.Ordered h fun e ch _ h => by
        split
        · exact h
        · exact ihD ch e h
    refine ⟨fun s e h => ?_, fun s stop e h => ?_⟩
    · rw [addDesc]
      split
      · exact h
      dsimp only
      split
      · exact foldl_inv Entering.Ordered (foldl_inv Entering.Ordered
          ⟨ins_pairwise h.1, union_pairwise h.2 _⟩ fun e x _ h => ihD x e h)
          fun e x _ h => ihA x _ e h
      · split
        · exact regions s _ ⟨ins_pairwise h.1, h.2⟩
        · exact ⟨ins_pairwise h.1, h.2⟩
    · rw [addAnc]
      refine foldl_inv Entering.Ordered h fun e a _ h => ?_
      dsimp only
      split
      · exact regions a _ ⟨ins_pairwise h.1, h.2⟩
      · exact ⟨ins_pairwise h.1, h.2⟩

theorem entrySet_ordered (r : Record) (ts : List (Transition × Dom)) :
    Entering.Ordered (c.entrySet r ts) :=
  foldl_inv Entering.Ordered ⟨.nil, .nil⟩ fun _ td _ h =>
    foldl_inv Entering.Ordered (foldl_inv Entering.Ordered ⟨h.1, union_pairwise h.2 _⟩
        fun e x _ h => (entry_ordered r td.2 _).1 x e h)
      fun e x _ h => (entry_ordered r td.2 _).2 x _ e h

theorem exitSet_sorted (cfg : List Nat) (r : Record) (ts : List Transition) :
    (c.exitSet cfg r ts).Pairwise (· < ·) := by
  refine foldl_inv (fun l : List Nat => l.Pairwise (· < ·)) .nil fun acc t _ h => ?_
  split
  · exact h
  · split
    · exact h
    · exact union_pairwise h _

theorem mem_documentOrder {ts : List Nat} {t : Nat} : t ∈ documentOrder ts ↔ t ∈ ts :=
  (List.mergeSort_perm ts _).mem_iff

theorem documentOrder_sorted {ts : List Nat} (h : ts.Nodup) :
    (documentOrder ts).Pairwise (· < ·) := by
  have h1 : (documentOrder ts).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b d h1 h2 => by simp at *; omega)
      (fun a b => by simp; omega) ts
  have h2 : (documentOrder ts).Nodup := (List.mergeSort_perm ts _).nodup_iff.2 h
  exact (h1.and h2).imp fun ⟨h1, h2⟩ => by
    simp only [decide_eq_true_eq] at h1
    omega

theorem select_nodup (g : Guards) (cfg : List Nat) (r : Record) (ev : Option String) :
    (c.select g cfg r ev).Nodup := by
  have : ∀ (l kept : List Nat), (kept ++ l).Nodup →
      (l.foldl (fun kept t1 => match c.preempts cfg r t1 kept with
        | none => kept
        | some gone => kept.filter (fun t => !gone.contains t) ++ [t1]) kept).Nodup := by
    intro l
    induction l with
    | nil => intro kept h; simpa using h
    | cons t l ih =>
      intro kept h
      rw [List.foldl_cons]
      refine ih _ ?_
      split
      · exact h.sublist ((List.Sublist.refl kept).append (List.sublist_cons_self t l))
      · rw [List.append_assoc]
        exact h.sublist (List.filter_sublist.append (List.Sublist.refl _))
  exact this _ [] (by simpa using c.enabled_nodup g cfg ev)

namespace Embeds

variable {J : Chart} {k n : Nat} {τ : Nat → Nat} {above : List Nat}

/-- The part hears nothing that is raised outside it. -/
structure Quiet (P : Embeds J c k n τ above) : Prop where
  states : ∀ s, s < J.size → P.inPart s = false → ∀ e ∈ J.says s, c.hears e = false
  transitions : ∀ t, t < J.tsize → P.own t = false → ∀ e ∈ (J.tr t).raises, c.hears e = false

/-- Two queues hold the same events the part hears, in the same order. -/
def Alike (_ : Embeds J c k n τ above) (q q' : List String) : Prop :=
  q.filter c.hears = q'.filter c.hears

theorem Alike.append {P : Embeds J c k n τ above} {q q' : List String} (h : P.Alike q q')
    {l l' : List String} (hl : P.Alike l l') : P.Alike (q ++ l) (q' ++ l') := by
  unfold Alike at *
  rw [List.filter_append, List.filter_append, h, hl]

theorem Alike.unheard {P : Embeds J c k n τ above} {l : List String}
    (h : ∀ e ∈ l, c.hears e = false) : P.Alike l [] :=
  List.filter_eq_nil_iff.2 fun e he => by simp [h e he]

theorem Alike.skip {P : Embeds J c k n τ above} {q q' : List String} (h : P.Alike q q')
    {l : List String} (hl : ∀ e ∈ l, c.hears e = false) : P.Alike (q ++ l) q' := by
  simpa using h.append (Alike.unheard hl)

theorem st_of_not_lt {s : Nat} (h : ¬s < J.size) : J.st s = Inhabited.default := by
  have : ¬s < J.states.size := h
  simp [st, Array.getD, this]

/-- What a state outside the part raises in its own content is not heard. -/
theorem Quiet.content {P : Embeds J c k n τ above} (hq : P.Quiet) {s : Nat}
    (hs : P.inPart s = false) : (∀ e ∈ (J.st s).onEntry, c.hears e = false) ∧
      (∀ e ∈ (J.st s).onExit, c.hears e = false) ∧
      (∀ e ∈ (J.st s).initialRaises, c.hears e = false) ∧
      ∀ e ∈ (J.historyDefault s).2, c.hears e = false := by
  by_cases hl : s < J.size
  · have := hq.states s hl hs
    simp only [says, List.mem_append] at this
    exact ⟨fun e he => this e (by simp [he]), fun e he => this e (by simp [he]),
      fun e he => this e (by simp [he]), fun e he => this e (by simp [he])⟩
  · have hd : (Inhabited.default : State).onEntry = [] ∧ (Inhabited.default : State).onExit = [] ∧
        (Inhabited.default : State).initialRaises = [] ∧
        (Inhabited.default : State).historyDefault = none :=
      ⟨rfl, rfl, rfl, rfl⟩
    simp [historyDefault, st_of_not_lt hl, hd]

theorem Quiet.done {P : Embeds J c k n τ above} (hq : P.Quiet) {s : Nat} (hl : s < J.size)
    (hs : P.inPart s = false) : c.hears (J.doneEvent s) = false :=
  hq.states s hl hs _ (by simp [says])

/-! ## Final states -/

theorem inFinalAux_eq {P : Embeds J c k n τ above} {cfg cfg' : List Nat} (h : P.View cfg cfg') :
    ∀ (f s : Nat), s < n → J.inFinalAux cfg f (s + k) = c.inFinalAux cfg' f s
  | 0, _, _ => rfl
  | f + 1, s, hs => by
    have hch : ∀ x ∈ c.childStates s, x < n := fun x hx =>
      P.child_lt s hs x (c.mem_children_of_mem_childStates hx)
    rw [inFinalAux, inFinalAux, P.isCompound_eq hs, P.isParallel_eq hs, P.childStates_eq hs]
    split
    · refine any_moved fun x hx => ?_
      rw [P.isFinal_eq (hch x hx)]
      congr 1
      rw [Bool.eq_iff_iff]
      simpa using h.2 x (hch x hx)
    · split
      · exact all_moved fun x hx => inFinalAux_eq h f x (hch x hx)
      · rfl

theorem inFinal_eq (hc : c.WF) {P : Embeds J c k n τ above} {cfg cfg' : List Nat}
    (h : P.View cfg cfg') {s : Nat} (hs : s < n) :
    J.inFinal cfg (s + k) = c.inFinal cfg' s := by
  have more : ∀ d, c.inFinalAux cfg' (c.size + 1 + d) s = c.inFinalAux cfg' (c.size + 1) s := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← ih]
      exact c.inFinalAux_succ cfg' (c.inFinalShort_eq_false hc
        (show c.size - s < c.size + 1 + d by omega))
  have hsize := P.size
  unfold inFinal
  rw [inFinalAux_eq h _ s hs, show J.size + 1 = c.size + 1 + (J.size - c.size) by omega, more]

theorem doneWalk_unheard {cfg : List Nat} : ∀ {l : List Nat},
    (∀ a ∈ l, c.hears (J.doneEvent a) = false) → ∀ e ∈ J.doneWalk cfg l, c.hears e = false
  | [], _, _, h => by cases h
  | a :: l, hl, e, h => by
    rw [doneWalk] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact hl a (by simp)
      · exact doneWalk_unheard (fun b hb => hl b (by simp [hb])) e h
    · cases h

theorem doneEvent_eq (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) :
    J.doneEvent (s + k) = c.doneEvent s := by
  unfold doneEvent
  rw [(P.content s hs).1]

theorem doneWalk_alike (hc : c.WF) {P : Embeds J c k n τ above} {cfg cfg' : List Nat}
    (h : P.View cfg cfg') (hab : ∀ a ∈ above, c.hears (J.doneEvent a) = false) :
    ∀ {l : List Nat}, (∀ a ∈ l, a < n) →
      P.Alike (J.doneWalk cfg (l.map (· + k) ++ above)) (c.doneWalk cfg' l)
  | [], _ => Alike.unheard (doneWalk_unheard hab)
  | a :: l, hl => by
    have ha := hl a (by simp)
    have hall : (J.childStates (a + k)).all (J.inFinal cfg) =
        (c.childStates a).all (c.inFinal cfg') := by
      rw [P.childStates_eq ha]
      exact all_moved fun x hx => inFinal_eq hc h
        (P.child_lt a ha x (c.mem_children_of_mem_childStates hx))
    rw [List.map_cons, List.cons_append, doneWalk, doneWalk, P.isParallel_eq ha, hall,
      P.doneEvent_eq ha]
    split
    · exact Alike.append (q := [_]) (q' := [_]) rfl
        (doneWalk_alike hc h hab fun b hb => hl b (by simp [hb]))
    · rfl

/-! ## The queue seen inside the part -/

theorem historyRaises_eq (P : Embeds J c k n τ above) {h : Nat} (hl : h < n) :
    (J.historyDefault (h + k)).2 = (c.historyDefault h).2 := by
  simp only [historyDefault, P.default h hl]
  cases (c.st h).historyDefault with
  | none => rfl
  | some d => cases d <;> rfl

theorem historyRaises_nil (hc : c.WF) {h : Nat} (hl : h < c.size) (hh : c.isHistory h = false) :
    (c.historyDefault h).2 = [] := by
  have hk := c.kindOk_of hc hl
  unfold kindOk at hk
  unfold historyDefault
  cases hd : (c.st h).historyDefault with
  | none => rfl
  | some d =>
    cases hkind : (c.st h).kind <;> simp [hkind, hd, isHistory, Chart.kind] at hk hh

/-- What the run of `J` and the run of `c` agree on while states are
entered. -/
def Going (P : Embeds J c k n τ above) (run run' : Run) : Prop :=
  P.View run.config run'.config ∧ P.Alike run.queue run'.queue

theorem enterStates_going (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} (hq : P.Quiet)
    {e e' : Entering} (he : P.Sees e e') (ho : Entering.Ordered e) (ho' : Entering.Ordered e')
    {run run' : Run} (h : P.Going run run') :
    P.Going (J.enterStates run e) (c.enterStates run' e') := by
  have hl : e.states.filter P.inPart = e'.states.map (· + k) := by
    have := he.states.filter ho.1 ho'.1 (f := P.inPart) (f' := fun _ => true)
      (fun x hx => P.inPart_iff.1 hx) fun y hy => P.inPart_iff.2 ⟨y, hy, rfl⟩
    rwa [List.filter_eq_self.2 fun _ _ => rfl] at this
  -- A state above the part is outside it.
  have habove : ∀ a ∈ above, P.inPart a = false := fun a ha => by
    have := P.above a ha
    simp only [inPart, decide_eq_false_iff_not]
    omega
  have hdone : ∀ a s, a ∈ J.ancestors s → P.inPart a = false → c.hears (J.doneEvent a) = false :=
    fun a s ha hp => hq.done (by
      have h1 := J.lt_of_mem_ancestors ha
      have h2 := J.lt_size_of_isDescendant (J.isDescendant_iff.2 ha)
      omega) hp
  rw [enterStates_fold, enterStates_fold]
  refine foldl_part (R := P.Going) hl (fun a b s hs ⟨h1, h2⟩ => ?_)
    (fun a b s hs hso ⟨h1, h2⟩ => ?_) h
  · have hsn := he.states.1 s hs
    obtain ⟨-, c1, -, c3⟩ := P.content s hsn
    have hcfg := h1.ins hsn
    have hdef : e.defaultEntry.contains (s + k) = e'.defaultEntry.contains s := by
      rw [Bool.eq_iff_iff]
      simpa using he.defaultEntry.2 s hsn
    have hhist : e.historyContent.filter (fun h => J.parent h == some (s + k)) =
        (e'.historyContent.filter (fun h => c.parent h == some s)).map (· + k) := by
      refine he.historyContent.filter ho.2 ho'.2 (fun x hx => ?_) fun y hy => ?_
      · exact P.of_below hJ hsn (J.isDescendant_of_parent hJ (beq_iff_eq.1 hx))
      · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, P.parent y s hy]
    have hfold : ∀ (l : List Nat) (q q' : List String), (∀ x ∈ l, x < n) → P.Alike q q' →
        P.Alike ((l.map (· + k)).foldl (fun q h => q ++ (J.historyDefault h).2) q)
          (l.foldl (fun q h => q ++ (c.historyDefault h).2) q') := by
      intro l
      induction l with
      | nil => exact fun _ _ _ h => h
      | cons x l ih =>
        intro q q' hl h
        rw [List.map_cons, List.foldl_cons, List.foldl_cons, P.historyRaises_eq (hl x (by simp))]
        exact ih _ _ (fun y hy => hl y (by simp [hy])) (h.append rfl)
    have hq1 : P.Alike
        ((e.historyContent.filter (fun h => J.parent h == some (s + k))).foldl
          (fun q h => q ++ (J.historyDefault h).2)
          (if e.defaultEntry.contains (s + k) then
            a.queue ++ (J.st (s + k)).onEntry ++ (J.st (s + k)).initialRaises
          else a.queue ++ (J.st (s + k)).onEntry))
        ((e'.historyContent.filter (fun h => c.parent h == some s)).foldl
          (fun q h => q ++ (c.historyDefault h).2)
          (if e'.defaultEntry.contains s then
            b.queue ++ (c.st s).onEntry ++ (c.st s).initialRaises
          else b.queue ++ (c.st s).onEntry)) := by
      rw [hhist, hdef, c1, c3]
      refine hfold _ _ _ (fun x hx => he.historyContent.1 x (List.mem_filter.1 hx).1) ?_
      split
      · exact (h2.append rfl).append rfl
      · exact h2.append rfl
    unfold enterState
    dsimp only
    rw [P.isFinal_eq hsn]
    split
    · cases hp : c.parent s with
      | some p =>
        have hpn := P.parent_lt s p hsn hp
        rw [(P.parent s p hsn).2 hp]
        refine ⟨hcfg, hq1.append (Alike.append (q := [_]) (q' := [_]) ?_ ?_)⟩
        · rw [P.doneEvent_eq hpn]
          rfl
        · rw [P.ancestors p hpn]
          refine doneWalk_alike hc hcfg (fun a ha => hdone a (p + k) ?_ (habove a ha))
            fun a ha => Nat.lt_trans (c.lt_of_mem_ancestors ha) hpn
          rw [P.ancestors p hpn]
          simp [ha]
      | none =>
        cases hJp : J.parent (s + k) with
        | none => exact ⟨hcfg, hq1⟩
        | some p =>
          have hanc := P.ancestors s hsn
          rw [c.ancestors_of_not_parent (by simp [hp]),
            J.ancestors_of_parent hJp (J.parent_lt hJ hJp), List.map_nil, List.nil_append] at hanc
          have hall : ∀ a ∈ p :: J.ancestors p, c.hears (J.doneEvent a) = false := fun a ha =>
            hdone a (s + k) (by rw [J.ancestors_of_parent hJp (J.parent_lt hJ hJp)]; exact ha)
              (habove a (hanc ▸ ha))
          refine ⟨hcfg, hq1.skip fun e he => ?_⟩
          rcases List.mem_cons.1 he with rfl | he
          · exact hall p (by simp)
          · exact doneWalk_unheard (fun a ha => hall a (by simp [ha])) e he
    · exact ⟨hcfg, hq1⟩
  · -- A state outside the part.
    obtain ⟨c1, -, c3, -⟩ := hq.content hso
    have hcfg : P.View (ins s a.config) b.config := ⟨h1.1, fun y hy => by
      rw [mem_ins, ← h1.2 y hy]
      refine or_iff_right fun e => ?_
      rw [← e, P.inPart_iff.2 ⟨y, hy, rfl⟩] at hso
      cases hso⟩
    have hhist : ∀ h ∈ e.historyContent.filter (fun h => J.parent h == some s),
        ∀ ev ∈ (J.historyDefault h).2, c.hears ev = false := by
      intro h hh
      have hp : J.parent h = some s := beq_iff_eq.1 (List.mem_filter.1 hh).2
      cases hin : P.inPart h
      · exact (hq.content hin).2.2.2
      · obtain ⟨y, hy, rfl⟩ := P.inPart_iff.1 hin
        have hnh : J.isHistory (y + k) = false := by
          rw [P.isHistory_eq hy]
          refine Bool.eq_false_iff.2 fun hyh => ?_
          obtain ⟨p, hyp⟩ := c.hist_parent hc (P.lt_size hy) hyh
          rw [(P.parent y p hy).2 hyp, Option.some.injEq] at hp
          rw [← hp, P.inPart_iff.2 ⟨p, P.parent_lt y p hy hyp, rfl⟩] at hso
          cases hso
        simp [historyRaises_nil hJ (J.lt_size_of_parent hp) hnh]
    have hfold : ∀ (l : List Nat) (q : List String), (∀ h ∈ l, ∀ ev ∈ (J.historyDefault h).2,
        c.hears ev = false) → P.Alike q b.queue →
        P.Alike (l.foldl (fun q h => q ++ (J.historyDefault h).2) q) b.queue := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons x l ih =>
        intro q hl h
        exact ih _ (fun y hy => hl y (by simp [hy])) (h.skip (hl x (by simp)))
    have hq1 : P.Alike
        ((e.historyContent.filter (fun h => J.parent h == some s)).foldl
          (fun q h => q ++ (J.historyDefault h).2)
          (if e.defaultEntry.contains s then a.queue ++ (J.st s).onEntry ++ (J.st s).initialRaises
          else a.queue ++ (J.st s).onEntry)) b.queue := by
      refine hfold _ _ hhist ?_
      split
      · exact (h2.skip c1).skip c3
      · exact h2.skip c1
    unfold enterState
    dsimp only
    split
    · cases hJp : J.parent s with
      | none => exact ⟨hcfg, hq1⟩
      | some p =>
        have hall : ∀ x ∈ J.ancestors s, c.hears (J.doneEvent x) = false := fun x hx =>
          hdone x s hx (Bool.eq_false_iff.2 fun hin => by
            obtain ⟨y, hy, rfl⟩ := P.inPart_iff.1 hin
            rw [P.inPart_iff.2 (P.of_below hJ hy (J.isDescendant_iff.2 hx))] at hso
            cases hso)
        rw [J.ancestors_of_parent hJp (J.parent_lt hJ hJp)] at hall
        refine ⟨hcfg, hq1.skip fun ev hev => ?_⟩
        rcases List.mem_cons.1 hev with rfl | hev
        · exact hall p (by simp)
        · exact doneWalk_unheard (fun a ha => hall a (by simp [ha])) ev hev
    · exact ⟨hcfg, hq1⟩

/-- What a run of `J` and a run of `c` agree on between microsteps: the run
of `c` is what the part sees of the run of `J`, and it runs on while no
top-level final state of `c` is active. `J` itself never halts. -/
structure Follows (P : Embeds J c k n τ above) (run run' : Run) : Prop where
  shadow : P.Shadow run.pair run'.pair
  running : run.running = true
  running' : run'.running = !c.halted run'.config
  reached : c.Reaches run'.pair
  livelock' : run'.livelock = false
  fewer : run'.microsteps ≤ run.microsteps

/-- The conditions under which a whole run of `J` is a run of `c` inside the
part: no transition of `J` crosses the boundary, the part hears nothing
raised outside it, the table of `J` keeps the order of `c`'s transitions, and
no top-level state of `J` is final. -/
structure Separate (P : Embeds J c k n τ above) (q : Nat) : Prop where
  loc : ∀ t, t < J.tsize → P.Local q t
  quiet : P.Quiet
  mono : ∀ a b, a < b → b < c.tsize → τ a < τ b
  root : ∀ s, J.parent s = none → J.isFinal s = false

theorem microstep_alike (hJ : J.WF) (hc : c.WF) {P : Embeds J c k n τ above} {q : Nat}
    (hsp : P.Separate q) {run run' : Run} (h : P.Shadow run.pair run'.pair)
    (ha : P.Alike run.queue run'.queue) (g : Guards) (ev : Option String) :
    P.Alike (J.microstepCore run ev (J.select g run.config run.history ev)).queue
      (c.microstepCore run' ev (c.select g run'.config run'.history ev)).queue := by
  have hl : ∀ t ∈ J.enabled g run.config ev, P.Local q t :=
    fun t ht => hsp.loc t (enabled_lt hJ ht)
  have hsel : P.Trans (J.select g run.config run.history ev)
      (c.select g run'.config run'.history ev) := select_eq hJ hc h hl
  have hnext := microstep_facts hJ hc h hl
  have hn := J.select_nodup g run.config run.history ev
  have hn' := c.select_nodup g run'.config run'.history ev
  have hlt : ∀ t ∈ J.select g run.config run.history ev, t < J.tsize :=
    fun t ht => enabled_lt hJ (J.mem_removeConflicting t ht)
  generalize J.select g run.config run.history ev = ts at *
  generalize c.select g run'.config run'.history ev = ts' at *
  obtain ⟨hex, hent, hview⟩ := hnext
  suffices hq : P.Alike
      (J.executeTransitionContent
        (J.exitStates run (J.exitSet run.config run.history (ts.map J.tr))).queue ts)
      (c.executeTransitionContent
        (c.exitStates run' (c.exitSet run'.config run'.history (ts'.map c.tr))).queue ts') from
    (enterStates_going hJ hc hsp.quiet hent (entrySet_ordered _ _) (entrySet_ordered _ _)
      (run := { J.exitStates run _ with queue := _ })
      (run' := { c.exitStates run' _ with queue := _ })
      ⟨hview.config, hq⟩).2
  -- The transitions' raises, in document order.
  have hdoc : (documentOrder ts).filter P.own = (documentOrder ts').map τ := by
    refine sorted_ext ((documentOrder_sorted hn).filter _) ?_ fun t => ?_
    · rw [List.pairwise_map]
      refine (documentOrder_sorted hn').imp_of_mem fun {a b} _ hb hab => ?_
      exact hsp.mono a b hab (hsel.2 b (mem_documentOrder.1 hb))
    · have := congrArg (t ∈ ·) hsel.1
      simpa [List.mem_filter, mem_documentOrder] using this
  have h' := h
  have hexit : (J.exitSet run.config run.history (ts.map J.tr)).reverse.filter P.inPart =
      (c.exitSet run'.config run'.history (ts'.map c.tr)).reverse.map (· + k) := by
    rw [List.filter_reverse, List.map_reverse]
    congr 1
    have hv : P.View (J.exitSet run.config run.history (ts.map J.tr))
        (c.exitSet run'.config run'.history (ts'.map c.tr)) := by
      refine ⟨fun y hy => ?_, hex⟩
      obtain ⟨_, _, _, _, _, hy, _⟩ := c.mem_exitSet.1 hy
      exact h.config.1 y hy
    have := hv.filter (J.exitSet_sorted _ _ _) (c.exitSet_sorted _ _ _) (f := P.inPart)
      (f' := fun _ => true) (fun x hx => P.inPart_iff.1 hx)
      fun y hy => P.inPart_iff.2 ⟨y, hy, rfl⟩
    rwa [List.filter_eq_self.2 fun _ _ => rfl] at this
  rw [exitStates_queue, exitStates_queue]
  refine foldl_part (R := P.Alike) hdoc (fun a b t ht h => ?_) (fun a b t ht hto h => ?_)
    (foldl_part (R := P.Alike) hexit (fun a b s hs h => ?_) (fun a b s hs hso h => ?_) ha)
  · rw [(P.label t (hsel.2 t (mem_documentOrder.1 ht))).2.2]
    exact h.append rfl
  · exact h.skip (hsp.quiet.transitions t (hlt t (mem_documentOrder.1 ht)) hto)
  · have hsn : s < n := by
      obtain ⟨_, _, _, _, _, hy, _⟩ := c.mem_exitSet.1 (List.mem_reverse.1 hs)
      exact h'.config.1 s hy
    rw [(P.content s hsn).2.2.1]
    exact h.append rfl
  · exact h.skip (hsp.quiet.content hso).2.1

theorem Follows.halted {P : Embeds J c k n τ above} {run run' : Run} (hc : c.WF)
    (hsep : c.HistorySeparated) (h : P.Follows run run') (hr : run'.running = false)
    (g : Guards) (ev : Option String) : c.select g run'.config run'.history ev = [] :=
  select_of_halted hc (c.reaches_legal hc hsep h.reached)
    (show c.halted run'.config = true by simpa [hr] using h.running') g _ ev

/-- `J` never halts in a microstep. -/
theorem root_not_halted {P : Embeds J c k n τ above} {q : Nat} (hsp : P.Separate q)
    (cfg : List Nat) : J.halted cfg = false := by
  simp only [Chart.halted, List.any_eq_false, Bool.and_eq_true, Option.isNone_iff_eq_none, not_and]
  exact fun s _ hs => by simp [hsp.root s hs]

theorem microstepCore_nil_queue {c : Chart} (run : Run) (ev : Option String) :
    (c.microstepCore run ev []).queue = run.queue := by
  simp [microstepCore, executeTransitionContent, documentOrder, exitSet, exitStates, entrySet,
    enterStates]

/-- A microstep of `J` keeps a run of `J` and a run of `c` together: `c`
takes the same event, or stays when it selects nothing. -/
theorem Follows.step (hJ : J.WF) (hc : c.WF) (hsep : c.HistorySeparated)
    {P : Embeds J c k n τ above} {q : Nat} (hsp : P.Separate q) {run run' : Run}
    (h : P.Follows run run') (g : Guards) (ev : Option String) :
    (c.select g run'.config run'.history ev = [] →
      P.Follows (J.microstepCore run ev (J.select g run.config run.history ev)) run' ∧
      P.Alike (J.microstepCore run ev (J.select g run.config run.history ev)).queue run.queue) ∧
    (c.select g run'.config run'.history ev ≠ [] →
      P.Follows (J.microstepCore run ev (J.select g run.config run.history ev))
        (c.microstepCore run' ev (c.select g run'.config run'.history ev))) := by
  have hl : ∀ t ∈ J.enabled g run.config ev, P.Local q t :=
    fun t ht => hsp.loc t (enabled_lt hJ ht)
  have hnext := microstep_shadow hJ hc h.shadow hl
  have hrun : (J.microstepCore run ev (J.select g run.config run.history ev)).running = true := by
    rw [microstepCore_running (h.shadow.sorted.imp Nat.ne_of_lt) (root_not_halted hsp _) h.running,
      root_not_halted hsp]
    rfl
  constructor
  · intro h0
    -- With nothing selected the run of `c` stays where it is.
    have hsame : (c.microstepCore run' ev []).pair = run'.pair :=
      (microstepCore_pair h.shadow.sorted' ev []).trans (microstepCore_nil _ ev)
    refine ⟨⟨?_, hrun, h.running', h.reached, h.livelock', ?_⟩, ?_⟩
    · rw [h0, hsame] at hnext
      exact hnext
    · rw [microstepCore_microsteps]
      have := h.fewer
      omega
    · have := microstep_alike hJ hc hsp (run' := { run' with queue := run.queue }) h.shadow rfl g ev
      rw [show c.select g ({ run' with queue := run.queue } : Run).config
        ({ run' with queue := run.queue } : Run).history ev = [] from h0] at this
      rwa [microstepCore_nil_queue] at this
  · intro h0
    have hr : run'.running = true := by
      cases hr : run'.running
      · exact absurd (h.halted hc hsep hr g ev) h0
      · rfl
    have hh : c.halted run'.config = false := by simpa [hr] using h.running'
    refine ⟨hnext, hrun, microstepCore_running (h.shadow.sorted'.imp Nat.ne_of_lt) hh hr ev _, ?_,
      (microstepCore_livelock _ _ _).trans h.livelock', ?_⟩
    · rw [microstepCore_pair h.shadow.sorted']
      exact .micro g ev h.reached hh h0
    · rw [microstepCore_microsteps, microstepCore_microsteps]
      have := h.fewer
      omega

/-- The queues agree but for events `J` dropped at the front, which select
nothing in the part as it stands. -/
def Waits (_ : Embeds J c k n τ above) (g : Guards) (run run' : Run) : Prop :=
  ∃ D, (∀ e ∈ D, c.select g run'.config run'.history (some e) = []) ∧
    (D ≠ [] → c.select g run'.config run'.history none = []) ∧
    run'.queue.filter c.hears = D ++ run.queue.filter c.hears

theorem nextInternal_none {c : Chart} {g : Guards} {cfg : List Nat} {r : Record} :
    ∀ {q : List String}, (∀ e ∈ q, c.select g cfg r (some e) = []) →
      c.nextInternal g cfg r q = none
  | [], _ => rfl
  | e :: q, h => by
    rw [nextInternal, h e (by simp)]
    exact nextInternal_none fun e he => h e (by simp [he])

theorem nextInternal_split {c : Chart} {g : Guards} {cfg : List Nat} {r : Record} :
    ∀ {q : List String}, (c.nextInternal g cfg r q = none ∧
        ∀ e ∈ q, c.select g cfg r (some e) = []) ∨
      ∃ pre e rest, q = pre ++ e :: rest ∧ (∀ x ∈ pre, c.select g cfg r (some x) = []) ∧
        c.select g cfg r (some e) ≠ [] ∧
        c.nextInternal g cfg r q = some (c.select g cfg r (some e), e, rest)
  | [] => Or.inl ⟨rfl, by simp⟩
  | e :: q => by
    by_cases h0 : c.select g cfg r (some e) = []
    · rw [nextInternal, h0]
      rcases nextInternal_split (c := c) (g := g) (cfg := cfg) (r := r) (q := q) with
        ⟨h1, h2⟩ | ⟨pre, x, rest, rfl, h1, h2, h3⟩
      · exact Or.inl ⟨h1, fun x hx => (List.mem_cons.1 hx).elim (· ▸ h0) (h2 x)⟩
      · exact Or.inr ⟨e :: pre, x, rest, rfl,
          fun y hy => (List.mem_cons.1 hy).elim (· ▸ h0) (h1 y), h2, h3⟩
    · refine Or.inr ⟨[], e, q, rfl, by simp, h0, ?_⟩
      rw [nextInternal]
      split
      · rename_i h
        exact absurd h h0
      · rfl

/-- The next event `c` takes is the first the part hears that selects
something. -/
theorem nextInternal_heard {c : Chart} (hc : c.WF) {g : Guards} {cfg : List Nat} {r : Record}
    {D rest : List String} {e : String} (hD : ∀ x ∈ D, c.select g cfg r (some x) = [])
    (he : c.select g cfg r (some e) ≠ []) : ∀ {q : List String},
      q.filter c.hears = D ++ e :: rest → ∃ rest', rest'.filter c.hears = rest ∧
        c.nextInternal g cfg r q = some (c.select g cfg r (some e), e, rest') := by
  intro q hq
  rcases nextInternal_split (c := c) (g := g) (cfg := cfg) (r := r) (q := q) with
    ⟨-, h2⟩ | ⟨pre, x, rest', rfl, h1, h2, h3⟩
  · have : e ∈ q.filter c.hears := by rw [hq]; simp
    exact absurd (h2 e (List.mem_filter.1 this).1) he
  · have hx : c.hears x = true := by
      cases h : c.hears x
      · exact absurd (select_unheard hc h) h2
      · rfl
    rw [List.filter_append, List.filter_cons_of_pos hx] at hq
    -- Both lists reach their first event that selects something.
    have key : ∀ (A D : List String) (B : List String),
        (∀ y ∈ A, c.select g cfg r (some y) = []) → (∀ y ∈ D, c.select g cfg r (some y) = []) →
        A ++ x :: B = D ++ e :: rest → x = e ∧ B = rest := by
      intro A
      induction A with
      | nil =>
        intro D B _ hD h
        cases D with
        | nil => simpa using h
        | cons d D =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact absurd (h.1 ▸ hD d (by simp)) h2
      | cons a A ih =>
        intro D B hA hD h
        cases D with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact absurd (h.1 ▸ hA a (by simp)) he
        | cons d D =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ih D B (fun y hy => hA y (by simp [hy])) (fun y hy => hD y (by simp [hy])) h.2
    obtain ⟨rfl, h⟩ := key _ D _ (fun y hy => h1 y (List.mem_filter.1 hy).1) hD hq
    exact ⟨rest', h, h3⟩

theorem macrostepAux_stopped {c : Chart} {g : Guards} {bound f : Nat} {run : Run}
    (h : run.running = false) : c.macrostepAux g bound (f + 1) run = run := by
  rw [macrostepAux]
  simp [h]

/-- **A macrostep of `J` is, inside the part, a macrostep of `c`**, unless
the run of `J` hits its bound on microsteps. -/
theorem macrostepAux_follows (hJ : J.WF) (hc : c.WF) (hsep : c.HistorySeparated)
    {P : Embeds J c k n τ above} {q : Nat} (hsp : P.Separate q) (g : Guards) (bound : Nat) :
    ∀ (f f' : Nat) (run run' : Run), f ≤ f' → P.Follows run run' →
      (run'.running = true → P.Waits g run run') →
      (J.macrostepAux g bound f run).livelock = false →
      (J.macrostepAux g bound f run).outOfFuel = false →
        P.Shadow (J.macrostepAux g bound f run).pair (c.macrostepAux g bound f' run').pair ∧
          c.Reaches (c.macrostepAux g bound f' run').pair ∧
          (c.macrostepAux g bound f' run').livelock = false
  | 0, _, _, _, _, _, _, _, ho => by cases ho
  | f + 1, 0, _, _, hf, _, _, _, _ => absurd hf (by omega)
  | f + 1, f' + 1, run, run', hf, h, hw, hll, hof => by
    have hl : ∀ ev, ∀ t ∈ J.enabled g run.config ev, P.Local q t :=
      fun ev t ht => hsp.loc t (enabled_lt hJ ht)
    -- What `J` does not select, `c` does not.
    have hnone : ∀ ev, J.select g run.config run.history ev = [] →
        c.select g run'.config run'.history ev = [] := fun ev h0 => by
      have hs : P.Trans (J.select g run.config run.history ev)
        (c.select g run'.config run'.history ev) := select_eq hJ hc h.shadow (hl ev)
      have := hs.1
      rw [h0, List.filter_nil, eq_comm, List.map_eq_nil_iff] at this
      exact this
    -- One microstep of `J` within the bound, and what follows it.
    have next : ∀ (run1 : Run) (ev : Option String), P.Follows run1 run' →
        run1.config = run.config → run1.history = run.history →
        (J.macrostepAux g bound f
          (J.microstep bound run1 ev (J.select g run.config run.history ev))).livelock = false →
        (J.macrostepAux g bound f
          (J.microstep bound run1 ev (J.select g run.config run.history ev))).outOfFuel = false →
        run1.microsteps < bound ∧ J.microstep bound run1 ev (J.select g run.config run.history ev) =
          J.microstepCore run1 ev (J.select g run1.config run1.history ev) := by
      intro run1 ev h1 e1 e2 hll hof
      unfold microstep at hll hof ⊢
      by_cases hb : run1.microsteps ≥ bound
      · simp only [hb, ite_true] at hll hof
        cases f with
        | zero => cases hof
        | succ f =>
          rw [macrostepAux_stopped rfl] at hll
          cases hll
      · simp only [hb, ite_false, e1, e2]
        exact ⟨by omega, trivial⟩
    rw [macrostepAux] at hll hof ⊢
    simp only [h.running, Bool.not_true, Bool.false_eq_true, ite_false] at hll hof ⊢
    cases h0 : J.select g run.config run.history none with
    | cons t ts =>
      -- An eventless microstep of `J`.
      simp only [h0] at hll hof ⊢
      rw [← h0] at hll hof ⊢
      obtain ⟨hb, he⟩ := next run none h rfl rfl hll hof
      rw [he] at hll hof ⊢
      obtain ⟨s1, s2⟩ := h.step hJ hc hsep hsp g none
      by_cases hc0 : c.select g run'.config run'.history none = []
      · obtain ⟨k1, k2⟩ := s1 hc0
        refine macrostepAux_follows hJ hc hsep hsp g bound f (f' + 1) _ run' (by omega) k1
          (fun hr => ?_) hll hof
        obtain ⟨D, d1, d2, d3⟩ := hw hr
        exact ⟨D, d1, d2, by rw [d3, k2]⟩
      · have k1 := s2 hc0
        have hr : run'.running = true := by
          cases hr : run'.running
          · exact absurd (h.halted hc hsep hr g none) hc0
          · rfl
        have hstep : c.macrostepAux g bound (f' + 1) run' = c.macrostepAux g bound f'
            (c.microstepCore run' none (c.select g run'.config run'.history none)) := by
          have hb' : ¬run'.microsteps ≥ bound := by have := h.fewer; omega
          rw [macrostepAux]
          simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false]
          rw [microstep, ite_eq_right hb']
        rw [hstep]
        refine macrostepAux_follows hJ hc hsep hsp g bound f f' _ _ (by omega) k1
          (fun _ => ?_) hll hof
        obtain ⟨D, -, d2, d3⟩ := hw hr
        have hD : D = [] := Classical.byContradiction fun hD => hc0 (d2 hD)
        rw [hD, List.nil_append] at d3
        exact ⟨[], by simp, by simp, (microstep_alike hJ hc hsp h.shadow d3.symm g none).symm⟩
    | nil =>
      have hc0 := hnone none h0
      simp only [h0] at hll hof ⊢
      rcases nextInternal_split (c := J) (g := g) (cfg := run.config) (r := run.history)
        (q := run.queue) with ⟨hn, hall⟩ | ⟨pre, e, rest, hq, hpre, hne, hn⟩
      · -- `J` has nothing left to take, and so has `c`.
        simp only [hn]
        cases hr : run'.running
        · rw [macrostepAux_stopped hr]
          exact ⟨h.shadow, h.reached, h.livelock'⟩
        · obtain ⟨D, d1, -, d3⟩ := hw hr
          have hcn : c.nextInternal g run'.config run'.history run'.queue = none := by
            refine nextInternal_none fun e he => ?_
            cases hh : c.hears e
            · exact select_unheard hc hh
            · have : e ∈ run'.queue.filter c.hears := List.mem_filter.2 ⟨he, hh⟩
              rw [d3] at this
              rcases List.mem_append.1 this with hm | hm
              · exact d1 e hm
              · exact hnone _ (hall e (List.mem_filter.1 hm).1)
          rw [macrostepAux]
          simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, hc0, hcn]
          exact ⟨h.shadow, h.reached, h.livelock'⟩
      · -- `J` takes the internal event `e`.
        simp only [hn] at hll hof ⊢
        have h1 : P.Follows { run with queue := rest, running := true } run' :=
          ⟨h.shadow, rfl, h.running', h.reached, h.livelock', h.fewer⟩
        obtain ⟨hb, he⟩ := next { run with queue := rest, running := true } (some e) h1
          rfl rfl hll hof
        rw [he] at hll hof ⊢
        obtain ⟨s1, s2⟩ := h1.step hJ hc hsep hsp g (some e)
        have hdrop : ∀ x ∈ pre.filter c.hears,
            c.select g run'.config run'.history (some x) = [] :=
          fun x hx => hnone _ (hpre x (List.mem_filter.1 hx).1)
        by_cases hce : c.select g run'.config run'.history (some e) = []
        · obtain ⟨k1, k2⟩ := s1 hce
          refine macrostepAux_follows hJ hc hsep hsp g bound f (f' + 1) _ run' (by omega) k1
            (fun hr => ?_) hll hof
          obtain ⟨D, d1, d2, d3⟩ := hw hr
          refine ⟨D ++ pre.filter c.hears ++ [e].filter c.hears, fun x hx => ?_, fun _ => hc0, ?_⟩
          · simp only [List.mem_append] at hx
            rcases hx with (hx | hx) | hx
            · exact d1 x hx
            · exact hdrop x hx
            · rw [List.mem_singleton.1 (List.mem_filter.1 hx).1]
              exact hce
          · rw [k2, d3, hq, show pre ++ e :: rest = pre ++ [e] ++ rest by simp,
              List.filter_append, List.filter_append]
            simp only [List.append_assoc]
        · have k1 := s2 hce
          have hr : run'.running = true := by
            cases hr : run'.running
            · exact absurd (h.halted hc hsep hr g _) hce
            · rfl
          obtain ⟨D, d1, -, d3⟩ := hw hr
          have hhe : c.hears e = true := by
            cases hh : c.hears e
            · exact absurd (select_unheard hc hh) hce
            · rfl
          rw [hq, List.filter_append, List.filter_cons_of_pos hhe, ← List.append_assoc] at d3
          obtain ⟨rest', r1, r2⟩ := nextInternal_heard hc (D := D ++ pre.filter c.hears)
            (fun x hx => (List.mem_append.1 hx).elim (d1 x) (hdrop x)) hce d3
          have hb' : ¬run'.microsteps ≥ bound := by
            have := h.fewer
            have : run.microsteps < bound := hb
            omega
          have hstep : c.macrostepAux g bound (f' + 1) run' = c.macrostepAux g bound f'
              (c.microstepCore { run' with queue := rest', running := true } (some e)
                (c.select g run'.config run'.history (some e))) := by
            rw [macrostepAux]
            simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, hc0, r2]
            rw [microstep, ite_eq_right hb']
          have h2 : P.Follows { run with queue := rest, running := true }
              { run' with queue := rest', running := true } :=
            ⟨h.shadow, rfl, hr ▸ h.running', h.reached, h.livelock', h.fewer⟩
          have k2 := (h2.step hJ hc hsep hsp g (some e)).2 hce
          rw [hstep]
          refine macrostepAux_follows hJ hc hsep hsp g bound f f' _ _ (by omega) k2
            (fun _ => ⟨[], by simp, by simp, ?_⟩) hll hof
          exact (microstep_alike hJ hc hsp (run := { run with queue := rest, running := true })
            (run' := { run' with queue := rest', running := true }) h.shadow r1.symm g
            (some e)).symm

/-- One external event, and its macrostep, seen inside the part. -/
theorem step_follows (hJ : J.WF) (hc : c.WF) (hsep : c.HistorySeparated)
    {P : Embeds J c k n τ above} {q : Nat} (hsp : P.Separate q) (g : Guards) (bound : Nat)
    {p p' : Pair} (h : P.Shadow p p') (hr : c.Reaches p') (ev : String)
    (hll : (J.step g bound p ev).livelock = false)
    (hof : (J.step g bound p ev).outOfFuel = false) :
    P.Shadow (J.step g bound p ev).pair (c.step g bound p' ev).pair ∧
      c.Reaches (c.step g bound p' ev).pair ∧ (c.step g bound p' ev).livelock = false := by
  have hl : ∀ t ∈ J.enabled g p.config (some ev), P.Local q t :=
    fun t ht => hsp.loc t (enabled_lt hJ ht)
  have hsel : P.Trans (J.select g p.config p.history (some ev))
    (c.select g p'.config p'.history (some ev)) := select_eq hJ hc h hl
  -- The run of `c` before its microstep: stopped when it has halted.
  have h0 : P.Follows (Run.ofPair p) { Run.ofPair p' with running := !c.halted p'.config } :=
    ⟨h, rfl, rfl, hr, rfl, Nat.le_refl _⟩
  have hs := h0.step hJ hc hsep hsp g (some ev)
  have hbase : c.step g bound p' ev = c.macrostepAux g bound (bound + 2)
      (match c.select g p'.config p'.history (some ev) with
        | [] => { Run.ofPair p' with running := !c.halted p'.config }
        | ts => c.microstep bound { Run.ofPair p' with running := !c.halted p'.config }
            (some ev) ts) := by
    unfold step
    dsimp only
    cases hh : c.halted p'.config
    · rfl
    · have : c.select g p'.config p'.history (some ev) = [] :=
        select_of_halted hc (c.reaches_legal hc hsep hr) hh g _ _
      simp only [this, ite_true]
      rw [macrostepAux_stopped rfl]
      rfl
  rw [hbase]
  unfold step at hll hof ⊢
  dsimp only at hll hof ⊢
  simp only [root_not_halted hsp, Bool.false_eq_true, ite_false] at hll hof ⊢
  unfold macrostep at hll hof ⊢
  by_cases hJ0 : J.select g p.config p.history (some ev) = []
  · have hc0 : c.select g p'.config p'.history (some ev) = [] := by
      have := hsel.1
      rw [hJ0, List.filter_nil, eq_comm, List.map_eq_nil_iff] at this
      exact this
    simp only [hJ0, hc0] at hll hof ⊢
    exact macrostepAux_follows hJ hc hsep hsp g bound _ _ _ _ (Nat.le_refl _) h0
      (fun _ => ⟨[], by simp, by simp, rfl⟩) hll hof
  · obtain ⟨t, ts, hts⟩ := List.exists_cons_of_ne_nil hJ0
    simp only [hts] at hll hof ⊢
    rw [← hts] at hll hof ⊢
    by_cases hb : (Run.ofPair p).microsteps ≥ bound
    · rw [microstep, ite_eq_left hb, macrostepAux_stopped rfl] at hll
      cases hll
    have hb' :
        ¬({ Run.ofPair p' with running := !c.halted p'.config } : Run).microsteps ≥ bound := hb
    rw [microstep, ite_eq_right hb] at hll hof ⊢
    by_cases hc0 : c.select g p'.config p'.history (some ev) = []
    · obtain ⟨k1, k2⟩ := hs.1 hc0
      simp only [hc0]
      exact macrostepAux_follows hJ hc hsep hsp g bound _ _ _ _ (Nat.le_refl _) k1
        (fun _ => ⟨[], by simp, by simp, k2.symm⟩) hll hof
    · have k1 := hs.2 hc0
      split
      · rename_i h
        exact absurd h hc0
      · rw [microstep, ite_eq_right hb']
        exact macrostepAux_follows hJ hc hsep hsp g bound _ _ _ _ (Nat.le_refl _) k1
          (fun _ => ⟨[], by simp, by simp,
            (microstep_alike hJ hc hsp (run := Run.ofPair p)
              (run' := { Run.ofPair p' with running := !c.halted p'.config }) h rfl
              g (some ev)).symm⟩) hll hof

/-- The macrosteps after a macrostep, seen inside the part. -/
theorem runsFrom_follows (hJ : J.WF) (hc : c.WF) (hsep : c.HistorySeparated)
    {P : Embeds J c k n τ above} {q : Nat} (hsp : P.Separate q) (bound : Nat) :
    ∀ (events : List (Guards × String)) (run run' : Run), P.Shadow run.pair run'.pair →
      c.Reaches run'.pair → (∀ r ∈ J.runsFrom bound run events, r.livelock = false) →
      (∀ r ∈ J.runsFrom bound run events, r.outOfFuel = false) →
      ∀ (i : Nat) (r r' : Run), (J.runsFrom bound run events)[i]? = some r →
        (c.runsFrom bound run' events)[i]? = some r' →
        P.Shadow r.pair r'.pair ∧ r'.livelock = false
  | [], _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | (g, ev) :: rest, run, run', h, hr, hll, hof, i, r, r', e1, e2 => by
    rw [runsFrom] at hll hof e1
    rw [runsFrom] at e2
    obtain ⟨k1, k2, k3⟩ := step_follows hJ hc hsep hsp g bound h hr ev (hll _ (by simp))
      (hof _ (by simp))
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e1 e2
      subst e1 e2
      exact ⟨k1, k3⟩
    | succ i =>
      exact runsFrom_follows hJ hc hsep hsp bound rest _ _ k1 k2
        (fun r hr => hll r (by simp [hr])) (fun r hr => hof r (by simp [hr])) i r r' e1 e2

/-- **A run of `J` is, inside the part, a run of `c`**, macrostep by
macrostep, for the same events, guards and bound, when the first entries
agree and no macrostep of `J` hits the bound. -/
theorem runs_shadow (hJ : J.WF) (hc : c.WF) (hsep : c.HistorySeparated)
    {P : Embeds J c k n τ above} {q : Nat} (hsp : P.Separate q)
    (hfirst : P.Shadow J.firstEntry.pair c.firstEntry.pair)
    (hent : P.Sees (J.entrySet [] [({ source := 0, targets := J.initial }, .root)])
      (c.entrySet [] [({ source := 0, targets := c.initial }, .root)]))
    (g : Guards) (bound : Nat) (events : List (Guards × String))
    (hll : ∀ r ∈ J.runs g bound events, r.livelock = false) {i : Nat} {r r' : Run}
    (e1 : (J.runs g bound events)[i]? = some r) (e2 : (c.runs g bound events)[i]? = some r') :
    P.Shadow r.pair r'.pair ∧ r'.livelock = false := by
  have hof := J.runs_outOfFuel hJ g bound events
  have hrun : ∀ c : Chart, c.firstEntry.running = !c.halted c.firstEntry.config :=
    fun _ => enterStates_running rfl _
  have h0 : P.Follows J.firstEntry c.firstEntry :=
    ⟨hfirst, by rw [hrun, root_not_halted hsp]; rfl, hrun c, .first, enterStates_livelock _ _, by
      rw [show c.firstEntry.microsteps = 0 from c.enterStates_microsteps _ _]
      exact Nat.zero_le _⟩
  have hq : P.Alike J.firstEntry.queue c.firstEntry.queue :=
    (enterStates_going hJ hc hsp.quiet hent (entrySet_ordered _ _) (entrySet_ordered _ _)
      (run := { config := [], history := [] }) (run' := { config := [], history := [] })
      ⟨⟨by simp, by simp⟩, rfl⟩).2
  rw [runs] at e1 hll hof
  rw [runs] at e2
  obtain ⟨k1, k2, k3⟩ := macrostepAux_follows hJ hc hsep hsp g bound (bound + 2) (bound + 2) _ _
    (Nat.le_refl _) h0 (fun _ => ⟨[], by simp, by simp, hq.symm⟩)
    (hll (J.start g bound) (by simp)) (hof (J.start g bound) (by simp))
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e1 e2
    subst e1 e2
    exact ⟨k1, k3⟩
  | succ i =>
    exact runsFrom_follows hJ hc hsep hsp bound events _ _ k1 k2
      (fun r hr => hll r (List.mem_cons_of_mem _ hr))
      (fun r hr => hof r (List.mem_cons_of_mem _ hr)) i r r' e1 e2

end Embeds

/-! ## The parts of a composed chart -/

/-- The part `c` of the composed chart `id` hears nothing the rest raises:
not the done events of the parallel state and of the regions, named
`regions`, and nothing one of the charts `others` raises. -/
def HearsNoOther (id : String) (regions : List String) (others : List Chart) (c : Chart) : Prop :=
  (∀ name ∈ id :: regions, c.hears ("done.state." ++ name) = false) ∧
    ∀ o ∈ others, ∀ e ∈ o.raised, c.hears e = false

instance (id : String) (regions : List String) (others : List Chart) (c : Chart) :
    Decidable (HearsNoOther id regions others c) := by
  unfold HearsNoOther
  infer_instance

theorem says_eq {J c : Chart} {k n : Nat} {τ : Nat → Nat} {above : List Nat}
    (P : Embeds J c k n τ above) {s : Nat} (hs : s < n) : J.says (s + k) = c.says s := by
  obtain ⟨c0, c1, c2, c3⟩ := P.content s hs
  simp only [says, c1, c2, c3, P.historyRaises_eq hs, P.doneEvent_eq hs]

/-- What the rest of a composed chart raises, a part that hears no other does
not hear. -/
theorem compose_separate {id : String} {parts : List (String × Chart)}
    (hJ : (compose id parts).WF) (hwf : ∀ p ∈ parts, p.2.WF)
    {pre post : List (String × Chart)} {name : String} {c : Chart} (hc : c.WF)
    (h : parts = pre ++ (name, c) :: post)
    (hq : HearsNoOther id (parts.map (·.1)) ((pre ++ post).map (·.2)) c) :
    ((compose_part (id := id) h).1.embeds hc).Separate (1 + width pre) := by
  have hother : ∀ {pre' name' c' post'}, parts = pre' ++ (name', c') :: post' →
      (pre = pre' ∧ c = c') ∨ c' ∈ (pre ++ post).map (·.2) := by
    intro pre' name' c' post' he
    rcases List.append_eq_append_iff.1 (h.symm.trans he) with ⟨l, rfl, h2⟩ | ⟨l, rfl, h2⟩
    · cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2
        exact Or.inl ⟨by simp, h2.1.2⟩
      | cons p l =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact Or.inr (by simp [h2.2])
    · cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2
        exact Or.inl ⟨by simp, h2.1.2.symm⟩
      | cons p l =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact Or.inr (by simp [← h2.1])
  refine ⟨fun t ht => compose_local hJ hwf hc h ht,
    ⟨fun s hs hso e he => ?_, fun t ht hto e he => ?_⟩,
    fun a b hab _ => by omega, fun s hs => ?_⟩
  · rcases compose_cover hs with rfl | ⟨pre', name', c', post', hp, rfl | ⟨s', hs', rfl⟩⟩
    · have hst : (compose id parts).st 0 = _ := compose_st_zero
      have : e = "done.state." ++ id := by
        simpa [says, historyDefault, doneEvent, hst] using he
      rw [this]
      exact hq.1 id (by simp)
    · obtain ⟨-, hst⟩ := compose_part (id := id) hp
      have : e = "done.state." ++ name' := by
        simpa [says, historyDefault, doneEvent, hst, region] using he
      rw [this]
      exact hq.1 name' (by simp [hp])
    · have hc' : c'.WF := hwf (name', c') (by simp [hp])
      rcases hother hp with ⟨rfl, rfl⟩ | ho
      · rw [Embeds.inPart_iff _ |>.2 ⟨s', hs', rfl⟩] at hso
        cases hso
      · rw [says_eq ((compose_part (id := id) hp).1.embeds hc') hs'] at he
        refine hq.2 c' ho e (List.mem_append_left _ ?_)
        exact List.mem_flatMap.2 ⟨s', List.mem_range.2 hs', he⟩
  · obtain ⟨pre', name', c', post', hp, t', ht', rfl⟩ := compose_tcover ht
    have hc' : c'.WF := hwf (name', c') (by simp [hp])
    have E := (compose_part (id := id) hp).1.embeds hc'
    rcases hother hp with ⟨rfl, rfl⟩ | ho
    · have hsrc := E.source t' ht'
      have hin := E.inPart_iff.2 ⟨_, E.source_lt t' ht', rfl⟩
      rw [Embeds.own, hsrc] at hto
      rw [show Embeds.inPart _ _ = true from hin] at hto
      cases hto
    · rw [show (compose id parts).tr (t' + twidth pre') = _ from
        (compose_part (id := id) hp).1.tr t' ht', Transition.moved] at he
      refine hq.2 c' ho e (List.mem_append_right _ ?_)
      exact List.mem_flatMap.2 ⟨t', List.mem_range.2 ht', he⟩
  · by_cases hl : s < (compose id parts).size
    · by_cases h0 : s = 0
      · rw [h0]
        simp [isFinal, kind, compose_st_zero]
      · have := (isDescendant_iff _).1 (root_above hwf hl h0)
        rw [ancestors_of_not_parent _ (by simp [hs])] at this
        cases this
    · simp only [isFinal, kind, Embeds.st_of_not_lt hl]
      rfl

/-- **A run of a composed chart is, inside a part that hears no other part, a
run of that part**: after the start and after each external event, the
configuration and the record of the composed chart, seen inside the part, are
those of the part's own run, for the same events, guards and bound. The run
of the composed chart must not hit the bound, and then the part's does not
either. -/
theorem compose_runs {id : String} {parts : List (String × Chart)}
    (hJ : (compose id parts).WF) (hwf : ∀ p ∈ parts, p.2.WF)
    {pre post : List (String × Chart)} {name : String} {c : Chart} (hc : c.WF)
    (hsep : c.HistorySeparated) (h : parts = pre ++ (name, c) :: post)
    (hq : HearsNoOther id (parts.map (·.1)) ((pre ++ post).map (·.2)) c)
    (g : Guards) (bound : Nat) (events : List (Guards × String))
    (hll : ∀ r ∈ (compose id parts).runs g bound events, r.livelock = false)
    {i : Nat} {r r' : Run} (e1 : ((compose id parts).runs g bound events)[i]? = some r)
    (e2 : (c.runs g bound events)[i]? = some r') :
    ((compose_part (id := id) h).1.embeds hc).Shadow r.pair r'.pair ∧ r'.livelock = false :=
  Embeds.runs_shadow hJ hc hsep (compose_separate hJ hwf hc h hq) (compose_first hJ hc h)
    (compose_firstEntry hJ hc h) g bound events hll e1 e2

end Chart
end ScxmlCore
