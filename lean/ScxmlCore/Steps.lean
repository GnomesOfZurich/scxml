import ScxmlCore.Embed
import ScxmlCore.Inside

/-!
# A microstep, one transition at a time

A microstep takes all its transitions at once: every exit, then every
entry. `Chart.microstep_split` says that taking the first of them alone, and
then the others together, ends in the same configuration and record, and
`Chart.microstep_path` that a microstep is a `Chart.Path`: its transitions
without a target first, then the others one by one, in the order the
microstep took them.

The domains of a microstep's transitions are pairwise apart, so the exit and
the entry of one neither touch the states inside another's domain
(`Chart.enter_same`, `Chart.mem_entrySet`) nor the records another reads
(`Chart.eff_agree`).
-/

namespace ScxmlCore

/-! ## The record's keys -/

/-- The keys of the record are in increasing order, as those of the crate's
map are. -/
def Record.Keyed (r : Record) : Prop := r.Pairwise (fun a b => a.1 < b.1)

theorem Record.Keyed.set {h : Nat} {v : List Nat} : ∀ {r : Record}, r.Keyed → (r.set h v).Keyed
  | [], _ => List.pairwise_singleton _ _
  | (k, w) :: rest, hr => by
    have hc := List.pairwise_cons.1 hr
    unfold Record.set
    split
    · rename_i hlt
      refine List.pairwise_cons.2 ⟨fun e he => ?_, hr⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact hlt
      · exact Nat.lt_trans hlt (hc.1 e he)
    · split
      · rename_i e
        have e : h = k := by simpa using e
        subst e
        exact List.pairwise_cons.2 hc
      · rename_i h1 h2
        refine List.pairwise_cons.2 ⟨fun e he => ?_, Record.Keyed.set hc.2⟩
        rcases Record.mem_set rest he with rfl | he
        · have : ¬h = k := by simpa using h2
          show k < h
          omega
        · exact hc.1 e he

theorem Record.get?_cons (k : Nat) (w : List Nat) (r : Record) (h : Nat) :
    Record.get? ((k, w) :: r) h = if k = h then some w else r.get? h := by
  unfold Record.get?
  rw [List.find?_cons]
  by_cases e : k = h
  · simp [e]
  · simp [beq_eq_false_iff_ne.2 e, e]

theorem Record.get?_none {h : Nat} : ∀ {r : Record}, (∀ e ∈ r, h < e.1) → r.get? h = none
  | [], _ => rfl
  | (k, w) :: r, hr => by
    have := hr (k, w) (List.mem_cons_self ..)
    simp only at this
    simp only [Record.get?_cons, show ¬k = h by omega, ite_false]
    exact Record.get?_none fun e he => hr e (List.mem_cons_of_mem _ he)

/-- Two records that hold the same for every state are equal. -/
theorem Record.ext_get? : ∀ {a b : Record}, a.Keyed → b.Keyed → (∀ h, a.get? h = b.get? h) → a = b
  | [], [], _, _, _ => rfl
  | [], (k, w) :: b, _, _, h => by
    have := h k
    simp [Record.get?] at this
  | (k, w) :: a, [], _, _, h => by
    have := h k
    simp [Record.get?] at this
  | (k, w) :: a, (k', w') :: b, ha, hb, h => by
    obtain ⟨a1, a2⟩ := List.pairwise_cons.1 ha
    obtain ⟨b1, b2⟩ := List.pairwise_cons.1 hb
    have none_a : Record.get? a k = none := Record.get?_none a1
    have none_b : Record.get? b k' = none := Record.get?_none b1
    simp only [Record.get?_cons] at h
    have hk : k = k' := by
      rcases Nat.lt_trichotomy k k' with hl | e | hl
      · have := h k
        simp [show ¬k' = k by omega,
          Record.get?_none fun e he => Nat.lt_trans hl (b1 e he)] at this
      · exact e
      · have := h k'
        simp [show ¬k = k' by omega,
          Record.get?_none fun e he => Nat.lt_trans hl (a1 e he)] at this
    subst hk
    have hw : w = w' := by simpa using h k
    rw [hw, Record.ext_get? a2 b2 fun x => ?_]
    by_cases e : k = x
    · rw [← e, none_a, none_b]
    · simpa [e] using h x

theorem foldl_same {α β : Type} {f g : β → α → β} : ∀ {l : List α} {b : β},
    (∀ b, ∀ x ∈ l, f b x = g b x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b x (List.mem_cons_self ..)]
    exact foldl_same fun b y hy => h b y (List.mem_cons_of_mem _ hy)

namespace Chart

variable (c : Chart)

theorem recordExits_keyed (cfg : List Nat) {r : Record} (hr : r.Keyed) (order : List Nat) :
    (c.recordExits cfg r order).Keyed :=
  foldl_inv Record.Keyed hr fun _ _ _ h => foldl_inv Record.Keyed h fun _ _ _ h => h.set

/-! ## Targets under two records -/

/-- Two records differ only for history states below whose parent no state
of `Z` lies. -/
def Differ (Z : Nat → Prop) (r r' : Record) : Prop :=
  ∀ h q, c.isHistory h = true → c.parent h = some q → r'.restores h ≠ r.restores h →
    ∀ y, Z y → c.isDescendant y q = false

/-- **The effective targets read no other record.** Under two records that
differ only for history states below whose parent no effective target lies,
the effective targets and the defaults taken are the same. -/
theorem eff_agree (hwf : c.WF) {r r' : Record} (hr : c.RecordGood r) :
    ∀ (f : Nat) (seen ts : List Nat), c.Call f seen ts →
      c.Differ (· ∈ c.effTargetsAux r f seen ts) r r' →
      c.effTargetsAux r' f seen ts = c.effTargetsAux r f seen ts
  | 0, _, _, h, _ => by obtain ⟨f, hf⟩ := h.pos c hwf; cases hf
  | f + 1, seen, ts, h, hd => by
    have same : ∀ x ∈ ts, c.isHistory x = true → r'.restores x = r.restores x := by
      intro x hx hh
      obtain ⟨y, hy, ho⟩ := (c.eff_facts hwf hr _ _ _ h).2 x hx
      rcases ho with ⟨h', -⟩ | ⟨-, q, hq, hyq⟩
      · simp [hh] at h'
      · refine Classical.byContradiction fun hne => ?_
        simp [hd x q hh hq hne y hy] at hyq
    rw [effTargetsAux, effTargetsAux]
    refine foldl_same fun acc x hx => ?_
    cases hh : c.isHistory x
    · rfl
    · simp only [same x hx hh, ite_true]
      cases he : r.restores x with
      | some v => rfl
      | none =>
        have hsub : ∀ y ∈ c.effTargetsAux r f (x :: seen) (c.historyDefault x).1,
            y ∈ c.effTargetsAux r (f + 1) seen ts := fun y hy =>
          (c.mem_effTargetsAux).2 ⟨x, hx, by rw [h.effOne_hist c hx hh, he]; exact hy⟩
        rw [eff_agree hwf hr f _ _ (h.next c hwf hx hh)
          fun a q ha hq hne y hy => hd a q ha hq hne y (hsub y hy)]

/-- Under two records that agree for its targets, a transition has the same
domain. -/
theorem domain_agree (hwf : c.WF) {r r' : Record} (hr : c.RecordGood r) {t : Transition}
    (hlt : ∀ x ∈ t.targets, x < c.size) (hd : c.Differ (· ∈ c.effTargets r t.targets) r r') :
    c.domain r' t = c.domain r t := by
  have : c.effTargets r' t.targets = c.effTargets r t.targets :=
    c.eff_agree hwf hr _ _ _ (Call.top c hwf hlt) hd
  unfold domain
  rw [this]

/-! ## Entries that do not meet -/

/-- Two entries hold the same states inside `d`. -/
def Same (d : Dom) (e e' : Entering) : Prop :=
  ∀ x, c.inside x d = true → (x ∈ e.states ↔ x ∈ e'.states)

variable {c}

theorem Same.ins {d : Dom} {e e' : Entering} (h : c.Same d e e') (s : Nat) (l l' m m' : List Nat)
    (b b' : Bool) :
    c.Same d ⟨ScxmlCore.ins s e.states, l, m, b⟩ ⟨ScxmlCore.ins s e'.states, l', m', b'⟩ :=
  fun x hx => by
    show x ∈ ScxmlCore.ins s e.states ↔ x ∈ ScxmlCore.ins s e'.states
    rw [mem_ins, mem_ins, h x hx]

theorem Same.fold {d : Dom} {F G : Entering → Nat → Entering} : ∀ {l : List Nat} {e e' : Entering},
    (∀ e e', ∀ x ∈ l, c.Same d e e' → c.Same d (F e x) (G e' x)) → c.Same d e e' →
      c.Same d (l.foldl F e) (l.foldl G e')
  | [], _, _, _, h => h
  | x :: l, _, _, hs, h =>
    Same.fold (l := l) (fun e e' y hy => hs e e' y (List.mem_cons_of_mem _ hy))
      (hs _ _ x (List.mem_cons_self ..) h)

variable (c)

theorem inside_of_mem_within {s a : Nat} {stop d : Dom} (ha : a ∈ c.ancestorsWithin s stop d) :
    c.inside a d = true :=
  List.all_eq_true.1 List.all_takeWhile a ha

/-- **An entry inside a domain sees only that domain.** From entries that
hold the same states inside `d`, and under records that differ only for
history states below whose parent no state inside `d` lies, `addDesc` and
`addAnc` below `d` enter the same states inside `d`. -/
theorem enter_same (hwf : c.WF) {r r' : Record} (hr : c.RecordGood r) {d : Dom}
    (hd : c.Differ (fun y => c.inside y d = true) r r') : ∀ f : Nat,
      (∀ s e e', s < c.size → c.inside s d = true → c.Same d e e' →
        c.Same d (c.addDesc r d f s e) (c.addDesc r' d f s e')) ∧
      ∀ s stop e e', c.Same d e e' →
        c.Same d (c.addAnc r d f s stop e) (c.addAnc r' d f s stop e')
  | 0 => ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  | f + 1 => by
    obtain ⟨ihD, ihA⟩ := enter_same hwf hr hd f
    have regions : ∀ s (e e' : Entering), c.inside s d = true → c.Same d e e' →
        c.Same d ((c.childStates s).foldl (fun e ch =>
            if e.states.any (fun x => c.isDescendant x ch) then e
            else c.addDesc r d f ch e) e)
          ((c.childStates s).foldl (fun e ch =>
            if e.states.any (fun x => c.isDescendant x ch) then e
            else c.addDesc r' d f ch e) e') := fun s e e' hs he =>
      Same.fold (fun e e' ch hch he => by
        have hp := ((c.mem_childStates_iff hwf).1 hch).1
        have hci := c.inside_trans (c.isDescendant_of_parent hwf hp) hs
        have : e.states.any (fun x => c.isDescendant x ch) =
            e'.states.any (fun x => c.isDescendant x ch) := by
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          exact exists_congr fun x => and_congr_left fun hx => he x (c.inside_trans hx hci)
        rw [this]
        split
        · exact he
        · exact ihD ch e e' (c.lt_size_of_parent hp) hci he) he
    refine ⟨fun s e e' hl hs he => ?_, fun s stop e e' he => ?_⟩
    · rw [addDesc, addDesc]
      split
      · exact he
      dsimp only
      split
      · rename_i hcomp
        have hini := (c.compound_facts hwf hl hcomp).2
        have below : ∀ y ∈ c.effTargets r (c.st s).initial, c.isDescendant y s = true := by
          intro y hy
          obtain ⟨-, -, x, hx, ho⟩ := (c.eff_facts hwf hr _ _ _
            (Call.top c hwf fun x hx => c.lt_size_of_isDescendant (hini x hx))).1 y hy
          rcases ho with ⟨-, rfl⟩ | ⟨-, q, hq, hyq⟩
          · exact hini _ hx
          · rcases c.isDescendant_iff_parent.1 (hini x hx) with ⟨q', hq', -, e⟩
            rw [hq] at hq'
            cases hq'
            rcases e with rfl | e
            · exact hyq
            · exact c.isDescendant_trans hyq e
        have heff : c.effTargets r' (c.st s).initial = c.effTargets r (c.st s).initial :=
          c.eff_agree hwf hr _ _ _
            (Call.top c hwf fun x hx => c.lt_size_of_isDescendant (hini x hx))
            fun h q hh hq hne y hy => hd h q hh hq hne y (c.inside_trans (below y hy) hs)
        rw [heff]
        exact Same.fold (fun e e' x _ he => ihA x _ e e' he)
          (Same.fold (fun e e' x hx he => ihD x e e' (c.lt_size_of_isDescendant (below x hx))
            (c.inside_trans (below x hx) hs) he) (he.ins s _ _ _ _ _ _))
      · split
        · exact regions s _ _ hs (he.ins s _ _ _ _ _ _)
        · exact he.ins s _ _ _ _ _ _
    · rw [addAnc, addAnc]
      refine Same.fold (fun e e' a ha he => ?_) he
      dsimp only
      split
      · exact regions a _ _ (c.inside_of_mem_within ha)
          (he.ins a _ _ _ _ _ _)
      · exact he.ins a _ _ _ _ _ _

/-- The entry of one transition below its domain, added to the entry `e`. -/
def enterRow (r : Record) (e : Entering) (td : Transition × Dom) : Entering :=
  (c.effTargets r td.1.targets).foldl (fun e s => c.addAnc r td.2 c.entryFuel s td.2 e)
    ((c.effTargets r td.1.targets).foldl (fun e s => c.addDesc r td.2 c.entryFuel s e)
      { e with historyContent := union e.historyContent (c.effDefaults r td.1.targets) })

/-- What `enterRow` needs of a row: its targets are states, and its effective
targets lie inside its domain. -/
def Fits (r : Record) (td : Transition × Dom) : Prop :=
  (∀ x ∈ td.1.targets, x < c.size) ∧ ∀ y ∈ c.effTargets r td.1.targets, c.inside y td.2 = true

theorem Fits.lt (hwf : c.WF) {r : Record} (hr : c.RecordGood r) {td : Transition × Dom}
    (h : c.Fits r td) : ∀ y ∈ c.effTargets r td.1.targets, y < c.size := fun y hy =>
  ((c.eff_facts hwf hr _ _ _ (Call.top c hwf h.1)).1 y hy).1

theorem RecordGood.below {r : Record} (hr : c.RecordGood r) : c.RecordBelow r := by
  intro h p v hp hv y hy
  obtain ⟨-, q, hq, hx⟩ := hr.held h v hv
  rw [hp] at hq
  cases hq
  exact (hx y hy).2.2

/-- The entry of a row enters states inside its domain alone. -/
theorem enterRow_outside (hwf : c.WF) {r : Record} (hr : c.RecordGood r) {td : Transition × Dom}
    (h : c.Fits r td) (e : Entering) {x : Nat} (hx : c.inside x td.2 = false) :
    x ∈ (c.enterRow r e td).states ↔ x ∈ e.states := by
  have adds := c.entry_adds hwf (hr.below c) (Z := fun y => c.inside y td.2 = true)
    (fun _ _ h1 h2 => c.inside_trans h1 h2) td.2 c.entryFuel
  exact (Adds.trans (fold_adds (fun e y hy => adds.1 y e (h.lt c hwf hr y hy) (h.2 y hy)) _)
    (fold_adds (fun e y _ => adds.2 y _ e fun a ha => c.inside_of_mem_within ha) _)
    x (by simp [hx])).1

/-- Entries of one row that hold the same states inside its domain do so
after it, under records that differ only for history states below whose
parent no state inside the domain lies. -/
theorem enterRow_same (hwf : c.WF) {r r' : Record} (hr : c.RecordGood r) {td : Transition × Dom}
    (h : c.Fits r td) (hd : c.Differ (fun y => c.inside y td.2 = true) r r') {e e' : Entering}
    (he : c.Same td.2 e e') : c.Same td.2 (c.enterRow r e td) (c.enterRow r' e' td) := by
  have heff : c.effTargets r' td.1.targets = c.effTargets r td.1.targets :=
    c.eff_agree hwf hr _ _ _ (Call.top c hwf h.1) fun a q ha hq hne y hy =>
      hd a q ha hq hne y (h.2 y hy)
  obtain ⟨h1, h2⟩ := c.enter_same hwf hr hd c.entryFuel
  unfold enterRow
  rw [heff]
  exact Same.fold (fun e e' x _ he => h2 x _ e e' he)
    (Same.fold (fun e e' x hx he => h1 x e e' (h.lt c hwf hr x hx) (h.2 x hx) he) he)

/-- **The entry of rows whose domains are apart is the entry of each.** -/
theorem mem_entrySet (hwf : c.WF) {r : Record} (hr : c.RecordGood r) {x : Nat} :
    ∀ (doms : List (Transition × Dom)) (e : Entering),
      doms.Pairwise (fun a b => c.DomApart a.2 b.2) → (∀ td ∈ doms, c.Fits r td) →
      (∀ td ∈ doms, ∀ y ∈ e.states, c.inside y td.2 = false) →
      (x ∈ (doms.foldl (c.enterRow r) e).states ↔
        x ∈ e.states ∨ ∃ td ∈ doms, x ∈ (c.enterRow r {} td).states)
  | [], e, _, _, _ => by simp
  | td :: doms, e, hp, hf, he => by
    have hf0 := hf td (List.mem_cons_self ..)
    have he0 := he td (List.mem_cons_self ..)
    have hempty : c.Same td.2 e {} := fun y hy =>
      ⟨fun hm => by simp [he0 y hm] at hy, fun hm => by cases hm⟩
    have hnone : c.Differ (fun y => c.inside y td.2 = true) r r :=
      fun _ _ _ _ hne => absurd rfl hne
    have step : ∀ y, y ∈ (c.enterRow r e td).states ↔
        y ∈ e.states ∨ y ∈ (c.enterRow r {} td).states := fun y => by
      cases hy : c.inside y td.2
      · rw [c.enterRow_outside hwf hr hf0 e hy, c.enterRow_outside hwf hr hf0 {} hy]
        simp
      · rw [c.enterRow_same hwf hr hf0 hnone hempty y hy]
        exact ⟨Or.inr, fun h => h.elim (fun hm => by simp [he0 y hm] at hy) id⟩
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    rw [List.foldl_cons, mem_entrySet hwf hr doms _ p2
      (fun td' h => hf td' (List.mem_cons_of_mem _ h)) fun td' h y hy => ?_, step, or_assoc]
    · simp
    · rcases (step y).1 hy with hm | hm
      · exact he td' (List.mem_cons_of_mem _ h) y hm
      · refine Bool.eq_false_iff.2 fun hi => (p1 td' h).disjoint c (x := y) ?_ hi
        refine Classical.byContradiction fun hn => ?_
        rw [c.enterRow_outside hwf hr hf0 {} (by simpa using hn)] at hm
        cases hm

/-! ## A microstep split -/

/-- What a run keeps of a pair: the four facts of `Chart.reaches_good`, and
the record's keys in order. -/
structure Kept (p : Pair) : Prop where
  legal : c.Legal p.config
  sorted : p.config.Pairwise (· < ·)
  record : c.RecordGood p.history
  nested : c.NestInv p.config p.history
  keyed : p.history.Keyed

/-- Transitions a microstep from `p` can take together: each has a target and
an active source, and no two conflict. -/
structure Together (p : Pair) (ts : List Nat) : Prop where
  targets : ∀ i ∈ ts, (c.tr i).targets ≠ []
  source : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize
  free : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false)

/-- The pair the microstep of the transitions `ts` from `p` ends in. -/
def taken (p : Pair) (ts : List Nat) : Pair := (c.microstepCore (Run.ofPair p) none ts).pair

/-- The event of a microstep changes its trace alone. -/
theorem microstepCore_taken (p : Pair) (ev : Option String) (ts : List Nat) :
    (c.microstepCore (Run.ofPair p) ev ts).pair = c.taken p ts := rfl

/-- A microstep ends with the record its exits leave. -/
theorem taken_history {p : Pair} (hs : p.config.Pairwise (· < ·)) (ts : List Nat) :
    (c.taken p ts).history = c.afterExits p ts := by
  show (c.microstepCore (Run.ofPair p) none ts).history = _
  rw [(c.microstepCore_facts _ _ _).1, (c.exitStates_config (Run.ofPair p) _ (hs.imp Nat.ne_of_lt)).2.2]
  rfl

/-- What a microstep from a kept pair stores, whether or not it ends in a legal
configuration: the configuration in document order, a good record, the
records of nested parents agreeing and the keys in order. -/
theorem Kept.stored (hwf : c.WF) {p : Pair} (hp : c.Kept p)
    {ts : List Nat} (hs : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false)) :
    (c.taken p ts).config.Pairwise (· < ·) ∧ c.RecordGood (c.taken p ts).history ∧
      c.NestInv (c.taken p ts).config (c.taken p ts).history ∧ (c.taken p ts).history.Keyed := by
  obtain ⟨-, h2, h3, h4⟩ :=
    c.microstep_keeps hwf hp.legal hp.sorted hp.record hp.nested none hs hf
  refine ⟨h2, h3, h4, ?_⟩
  show (c.microstepCore (Run.ofPair p) none ts).history.Keyed
  rw [(c.microstepCore_facts _ _ _).1, (c.exitStates_config (Run.ofPair p) _ (hp.sorted.imp Nat.ne_of_lt)).2.2]
  exact c.recordExits_keyed _ hp.keyed _

/-- A microstep from a kept pair that ends in a legal configuration ends in a
kept pair. -/
theorem Kept.taken_of_legal (hwf : c.WF) {p : Pair} (hp : c.Kept p)
    {ts : List Nat} (hs : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false))
    (hl : c.Legal (c.taken p ts).config) : c.Kept (c.taken p ts) :=
  let ⟨h1, h2, h3, h4⟩ := hp.stored c hwf hs hf
  ⟨hl, h1, h2, h3, h4⟩

theorem Kept.taken (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (hp : c.Kept p)
    {ts : List Nat} (hs : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false)) :
    c.Kept (c.taken p ts) :=
  hp.taken_of_legal c hwf hs hf
    (c.microstep_good hwf hsep hp.legal hp.sorted hp.record hp.nested none hs hf).1

/-- Every pair a run reaches keeps the facts. -/
theorem Reaches.kept (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (h : c.Reaches p) :
    c.Kept p := by
  induction h with
  | first =>
    obtain ⟨h1, h2, h3, h4⟩ := c.reaches_good hwf hsep .first
    refine ⟨h1, h2, h3, h4, ?_⟩
    show c.firstEntry.history.Keyed
    rw [firstEntry]
    dsimp only
    rw [(c.enterStates_config _ _).2.2]
    exact List.Pairwise.nil
  | micro g ev _ _ _ ih =>
    exact ih.taken c hwf hsep (fun _ hi => c.select_source hwf ih.legal hi)
      (c.select_conflictFree g _ _ ev)

theorem targets_lt (hwf : c.WF) {i : Nat} (hi : i < c.tsize) :
    ∀ x ∈ (c.tr i).targets, x < c.size := by
  have := hwf.2.2 i hi
  simp only [transitionOk, Bool.and_eq_true] at this
  exact fun x hx => c.targetList_lt this.2 hx

theorem exists_domain (hwf : c.WF) (r : Record) {i : Nat} (hi : i < c.tsize)
    (hne : (c.tr i).targets ≠ []) : ∃ d, c.domain r (c.tr i) = some d := by
  have : c.effTargets r (c.tr i).targets ≠ [] :=
    c.eff_ne_nil hwf (Call.top c hwf (c.targets_lt hwf hi)) hne
  unfold domain
  simp only [List.isEmpty_iff, this, ite_false]
  split <;> exact ⟨_, rfl⟩

/-- `i` is one of `ts`, and its domain under `r` is `d`. -/
def Row (r : Record) (ts : List Nat) (i : Nat) (d : Dom) : Prop :=
  i ∈ ts ∧ c.domain r (c.tr i) = some d

theorem Together.apart (hwf : c.WF) {p : Pair} (hp : c.Kept p) {ts : List Nat}
    (h : c.Together p ts) : ts.Pairwise (fun i j => ∀ d d', c.domain p.history (c.tr i) = some d →
      c.domain p.history (c.tr j) = some d' → c.DomApart d d') := by
  refine h.free.imp_of_mem fun {i j} hi hj hc d d' hd hd' => ?_
  exact c.domApart_of_conflict hc (h.targets i hi) (h.targets j hj) hd hd'
    (c.domain_active hwf hp.legal (h.source i hi).1 hd).2
    (c.domain_active hwf hp.legal (h.source j hj).1 hd').2

theorem Together.same_or_apart (hwf : c.WF) {p : Pair} (hp : c.Kept p) {ts : List Nat}
    (h : c.Together p ts) {i j : Nat} {d d' : Dom} (hi : c.Row p.history ts i d)
    (hj : c.Row p.history ts j d') : d = d' ∨ c.DomApart d d' := by
  by_cases e : i = j
  · subst e
    exact Or.inl (Option.some.inj (hi.2.symm.trans hj.2))
  · rcases pairwise_mem' (h.apart c hwf hp) hi.1 hj.1 e with h | h
    · exact Or.inr (h _ _ hi.2 hj.2)
    · exact Or.inr ((h _ _ hj.2 hi.2).symm c)

/-- The microstep of `ts` from `p` exits `a`. -/
def Exits (p : Pair) (ts : List Nat) (a : Nat) : Prop :=
  a ∈ p.config ∧ ∃ i d, c.Row p.history ts i d ∧ c.inside a d = true

/-- **What a microstep changes.** The record: each history state whose parent
is active and inside some domain records. The configuration: what lies
inside some domain leaves, and what each row enters on its own comes in. -/
theorem taken_facts (hwf : c.WF) {p : Pair} (hp : c.Kept p)
    {ts : List Nat} (h : c.Together p ts) :
    (∀ k a, c.isHistory k = true → c.parent k = some a →
      (c.Exits p ts a → (c.taken p ts).history.get? k = some (c.recordOf p.config a k)) ∧
      (¬c.Exits p ts a → (c.taken p ts).history.get? k = p.history.get? k)) ∧
    (∀ k, c.isHistory k = false → (c.taken p ts).history.get? k = p.history.get? k) ∧
    (∀ i d, c.Row p.history ts i d → c.Fits (c.taken p ts).history (c.tr i, d)) ∧
    ∀ x, x ∈ (c.taken p ts).config ↔
      (x ∈ p.config ∧ ∀ i d, c.Row p.history ts i d → c.inside x d = false) ∨
      ∃ i d, c.Row p.history ts i d ∧
        x ∈ (c.enterRow (c.taken p ts).history {} (c.tr i, d)).states := by
  have hgood := (hp.stored c hwf h.source h.free).2.1
  obtain ⟨m1, m2, -⟩ := c.microstepCore_facts (Run.ofPair p) none ts
  obtain ⟨x1, -, x3⟩ := c.exitStates_config (Run.ofPair p)
    (c.exitSet p.config p.history (ts.map c.tr)) (hp.sorted.imp Nat.ne_of_lt)
  have mem_exit : ∀ x, x ∈ c.exitSet p.config p.history (ts.map c.tr) ↔
      c.Exits p ts x := by
    intro x
    rw [c.mem_exitSet]
    constructor
    · rintro ⟨t, ht, -, d, hd, hx, hi⟩
      obtain ⟨i, hi', rfl⟩ := List.mem_map.1 ht
      exact ⟨hx, i, d, ⟨hi', hd⟩, hi⟩
    · rintro ⟨hx, i, d, ⟨hi, hd⟩, hxd⟩
      exact ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, h.targets i hi, d, hd, hx, hxd⟩
  have hget : ∀ k, (c.taken p ts).history.get? k =
      (c.recordExits p.config p.history
        (c.exitSet p.config p.history (ts.map c.tr)).reverse).get? k := by
    intro k
    show (c.microstepCore (Run.ofPair p) none ts).history.get? k = _
    rw [m1]
    exact congrArg (Record.get? · k) x3
  have hyes : ∀ k a, c.isHistory k = true → c.parent k = some a →
      (c.Exits p ts a → (c.taken p ts).history.get? k = some (c.recordOf p.config a k)) ∧
      (¬c.Exits p ts a → (c.taken p ts).history.get? k = p.history.get? k) := by
    intro k a hk ha
    have hc : (c.isHistory k = true ∧ ∃ q, c.parent k = some q ∧
        q ∈ (c.exitSet p.config p.history (ts.map c.tr)).reverse) ↔ c.Exits p ts a := by
      simp only [List.mem_reverse, mem_exit, hk, ha, Option.some.injEq, exists_eq_left', true_and]
    rw [hget, c.recordExits_get? hwf]
    exact ⟨fun h => by rw [ite_eq_left (hc.2 h), ha]; rfl,
      fun h => ite_eq_right fun h' => h (hc.1 h')⟩
  have hno : ∀ k, c.isHistory k = false → (c.taken p ts).history.get? k = p.history.get? k := by
    intro k hk
    rw [hget, c.recordExits_get? hwf]
    simp [hk]
  have fits : ∀ i d, c.Row p.history ts i d → c.Fits (c.taken p ts).history (c.tr i, d) := by
    intro i d hi
    have hlt := c.targets_lt hwf (h.source i hi.1).2
    refine ⟨hlt, c.eff_stays hwf hp.record hgood hi.2 hlt fun a q ha hq hne => ?_⟩
    by_cases hx : c.Exits p ts q
    · obtain ⟨-, j, d', hj, hqd⟩ := hx
      exact ⟨d', hqd, h.same_or_apart c hwf hp hi hj⟩
    · rw [restores_eq, restores_eq, (hyes a q ha hq).2 hx] at hne
      exact absurd rfl hne
  refine ⟨hyes, hno, fits, fun x => ?_⟩
  show x ∈ (c.microstepCore (Run.ofPair p) none ts).config ↔ _
  rw [m2, ← m1]
  simp only [Run.ofPair] at x1 ⊢
  rw [x1, mem_exit]
  refine or_congr ⟨fun ⟨hx, hn⟩ => ⟨hx, fun i d hi => Bool.eq_false_iff.2 fun hi' =>
      hn ⟨hx, i, d, hi, hi'⟩⟩, fun ⟨hx, hk⟩ => ⟨hx, fun ⟨_, i, d, hi, hi'⟩ => by
      simp [hk i d hi] at hi'⟩⟩ ?_
  have mem_doms : ∀ td : Transition × Dom, td ∈ (ts.map c.tr).filterMap (fun t =>
      if t.targets.isEmpty then none else (c.domain p.history t).map (t, ·)) ↔
      ∃ i d, c.Row p.history ts i d ∧ td = (c.tr i, d) := by
    intro td
    simp only [List.mem_filterMap, List.mem_map]
    constructor
    · rintro ⟨-, ⟨i, hi, rfl⟩, hf⟩
      split at hf
      · cases hf
      · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hf
        exact ⟨i, d, ⟨hi, hd⟩, rfl⟩
    · rintro ⟨i, d, ⟨hi, hd⟩, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, by simp [List.isEmpty_iff, h.targets i hi, hd]⟩
  refine Iff.trans (c.mem_entrySet hwf (r := (c.taken p ts).history) hgood _ {} ?_
    (fun td htd => ?_) fun _ _ _ hy => by cases hy) ?_
  · rw [List.filterMap_map]
    refine List.Pairwise.filterMap _ (fun i j hij b hb b' hb' => ?_) (h.apart c hwf hp)
    simp only [Function.comp] at hb hb'
    split at hb
    · cases hb
    · split at hb'
      · cases hb'
      · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hb
        obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hb'
        exact hij d d' hd hd'
  · obtain ⟨i, d, hi, rfl⟩ := (mem_doms td).1 htd
    exact fits i d hi
  · constructor
    · rintro (hx | ⟨td, htd, hx⟩)
      · cases hx
      · obtain ⟨i, d, hi, rfl⟩ := (mem_doms td).1 htd
        exact ⟨i, d, hi, hx⟩
    · rintro ⟨i, d, hi, hx⟩
      exact Or.inr ⟨_, (mem_doms _).2 ⟨i, d, hi, rfl⟩, hx⟩

/-- What a row enters on its own lies inside its domain. -/
theorem enterRow_inside (hwf : c.WF) {r : Record} (hr : c.RecordGood r) {td : Transition × Dom}
    (h : c.Fits r td) {x : Nat} (hx : x ∈ (c.enterRow r {} td).states) :
    c.inside x td.2 = true :=
  Classical.byContradiction fun hn => by
    rw [c.enterRow_outside hwf hr h {} (by simpa using hn)] at hx
    cases hx

/-- The transitions `a :: ts` are taken together from `p`, and `a` has the
domain `da`: where `microstep_split_of_legal` and `legal_first` start. -/
structure Split (p : Pair) (a : Nat) (ts : List Nat) (da : Dom) : Prop where
  kept : c.Kept p
  together : c.Together p (a :: ts)
  domain : c.domain p.history (c.tr a) = some da

theorem Together.split (hwf : c.WF) {p : Pair} (hp : c.Kept p) {a : Nat} {ts : List Nat}
    (h : c.Together p (a :: ts)) : ∃ da, c.Split p a ts da :=
  have ⟨da, hda⟩ := c.exists_domain hwf p.history (h.source a (List.mem_cons_self ..)).2
    (h.targets a (List.mem_cons_self ..))
  ⟨da, hp, h, hda⟩

namespace Split

variable {c} {p : Pair} {a : Nat} {ts : List Nat} {da : Dom}

theorem one (h : c.Split p a ts da) : c.Together p [a] :=
  ⟨fun _ hi => List.mem_singleton.1 hi ▸ h.together.targets a (List.mem_cons_self ..),
    fun _ hi => List.mem_singleton.1 hi ▸ h.together.source a (List.mem_cons_self ..),
    List.pairwise_singleton _ _⟩

theorem kept_one (hwf : c.WF) (h : c.Split p a ts da) (hl : c.Legal (c.taken p [a]).config) :
    c.Kept (c.taken p [a]) :=
  h.kept.taken_of_legal c hwf h.one.source h.one.free hl

theorem record_one (hwf : c.WF) (h : c.Split p a ts da) :
    c.RecordGood (c.taken p [a]).history :=
  (h.kept.stored c hwf h.one.source h.one.free).2.1

theorem row_one (h : c.Split p a ts da) (i : Nat) (d : Dom) :
    c.Row p.history [a] i d ↔ i = a ∧ d = da := by
  simp only [Row, List.mem_singleton]
  exact and_congr_right fun e => by rw [e, h.domain, Option.some.injEq, eq_comm]

theorem row_cons (h : c.Split p a ts da) (i : Nat) (d : Dom) :
    c.Row p.history (a :: ts) i d ↔ (i = a ∧ d = da) ∨ c.Row p.history ts i d := by
  rw [← h.row_one]
  simp only [Row, List.mem_cons, List.not_mem_nil, or_false, or_and_right]

/-- Each other row has a domain, apart from that of `a`. -/
theorem apart (hwf : c.WF) (h : c.Split p a ts da) {i : Nat} {d : Dom}
    (hi : c.Row p.history ts i d) : c.DomApart da d :=
  (List.pairwise_cons.1 (h.together.apart c hwf h.kept)).1 i hi.1 da d h.domain hi.2

/-- What `a` enters lies inside its domain. -/
theorem inside_one (hwf : c.WF) (h : c.Split p a ts da) {x : Nat}
    (hx : x ∈ (c.enterRow (c.taken p [a]).history {} (c.tr a, da)).states) :
    c.inside x da = true :=
  have ⟨_, _, f1, _⟩ := c.taken_facts hwf h.kept h.one
  c.enterRow_inside hwf (h.record_one hwf) (f1 a da ((h.row_one a da).2 ⟨rfl, rfl⟩)) hx

/-- The configuration after `a`: what lies outside its domain, and what it
enters. -/
theorem mem_one (hwf : c.WF) (h : c.Split p a ts da) (x : Nat) :
    x ∈ (c.taken p [a]).config ↔ (x ∈ p.config ∧ c.inside x da = false) ∨
      x ∈ (c.enterRow (c.taken p [a]).history {} (c.tr a, da)).states := by
  rw [(c.taken_facts hwf h.kept h.one).2.2.2]
  simp [h.row_one, and_assoc]

/-- Inside the domain of another row nothing changes. -/
theorem still (hwf : c.WF) (h : c.Split p a ts da) {i : Nat} {d : Dom}
    (hi : c.Row p.history ts i d) {x : Nat} (hx : c.inside x d = true) :
    x ∈ (c.taken p [a]).config ↔ x ∈ p.config := by
  have hn : ¬c.inside x da = true := fun hx' => (h.apart hwf hi).disjoint c hx' hx
  rw [h.mem_one hwf]
  exact ⟨fun h' => h'.elim (·.1) fun h' => absurd (h.inside_one hwf h') hn,
    fun h' => .inl ⟨h', Bool.eq_false_iff.2 hn⟩⟩

theorem exits_one (h : c.Split p a ts da) (q : Nat) :
    c.Exits p [a] q ↔ q ∈ p.config ∧ c.inside q da = true := by
  simp [Exits, h.row_one, and_assoc]

/-- The other rows keep their domains. -/
theorem row_rest (hwf : c.WF) (h : c.Split p a ts da) (i : Nat) (d : Dom) :
    c.Row (c.taken p [a]).history ts i d ↔ c.Row p.history ts i d := by
  refine and_congr_right fun hi => ?_
  have hi' := List.mem_cons_of_mem a hi
  have hlt := c.targets_lt hwf (h.together.source i hi').2
  obtain ⟨d, hd⟩ := c.exists_domain hwf p.history (h.together.source i hi').2
    (h.together.targets i hi')
  rw [c.domain_agree hwf h.kept.record hlt fun k q hk hq hne y hy => ?_]
  refine Bool.eq_false_iff.2 fun hyq => ?_
  by_cases hx : c.Exits p [a] q
  · exact (h.apart hwf ⟨hi, hd⟩).disjoint c (c.inside_trans hyq ((h.exits_one q).1 hx).2)
      (c.effTargets_inside_domain hd y hy)
  · rw [restores_eq, restores_eq, ((c.taken_facts hwf h.kept h.one).1 k q hk hq).2 hx] at hne
    exact hne rfl

/-- The other rows can be taken together after `a`. -/
theorem rest (hwf : c.WF) (h : c.Split p a ts da) : c.Together (c.taken p [a]) ts := by
  refine ⟨fun i hi => h.together.targets i (List.mem_cons_of_mem _ hi), fun i hi => ?_,
    (List.pairwise_cons.1 h.together.free).2.imp_of_mem fun {i j} hi hj hc => ?_⟩
  · have hi' := List.mem_cons_of_mem a hi
    obtain ⟨hs, hit⟩ := h.together.source i hi'
    refine ⟨(h.mem_one hwf _).2 (Or.inl ⟨hs, Bool.eq_false_iff.2 fun hin => ?_⟩), hit⟩
    obtain ⟨d, hd⟩ := c.exists_domain hwf p.history hit (h.together.targets i hi')
    obtain ⟨a1, a2, rfl, rfl, hne, h12, h21⟩ := h.apart hwf ⟨hi, hd⟩
    rcases c.domain_above hd with e | e
    · subst e
      simp [inside, h21] at hin
    · rcases c.under_comparable (Or.inr hin) (Or.inr (c.isDescendant_iff.2 e)) with
        (e | e) | (e | e)
      · exact hne e
      · simp [h12] at e
      · exact hne e.symm
      · simp [h21] at e
  · refine Bool.eq_false_iff.2 fun hc' => ?_
    obtain ⟨x, hx1, hx2⟩ := c.conflict_iff.1 hc'
    obtain ⟨t1, d, hd, hxc, hxd⟩ := c.mem_exitSet_one.1 hx1
    obtain ⟨t2, d', hd', -, hxd'⟩ := c.mem_exitSet_one.1 hx2
    have hd := ((h.row_rest hwf i d).1 ⟨hi, hd⟩)
    have hd' := ((h.row_rest hwf j d').1 ⟨hj, hd'⟩)
    have hxp := (h.still hwf hd hxd).1 hxc
    exact Bool.eq_false_iff.1 hc (c.conflict_iff.2 ⟨x, c.mem_exitSet_one.2 ⟨t1, d, hd.2, hxp, hxd⟩,
      c.mem_exitSet_one.2 ⟨t2, d', hd'.2, hxp, hxd'⟩⟩)

theorem exits_rest (hwf : c.WF) (h : c.Split p a ts da) (q : Nat) :
    c.Exits (c.taken p [a]) ts q ↔
      q ∈ p.config ∧ ∃ i d, c.Row p.history ts i d ∧ c.inside q d = true := by
  simp only [Exits, h.row_rest hwf]
  exact ⟨fun ⟨hq, i, d, hi, hqd⟩ => ⟨(h.still hwf hi hqd).1 hq, i, d, hi, hqd⟩,
    fun ⟨hq, i, d, hi, hqd⟩ => ⟨(h.still hwf hi hqd).2 hq, i, d, hi, hqd⟩⟩

theorem exits_cons (hwf : c.WF) (h : c.Split p a ts da) (q : Nat) :
    c.Exits p (a :: ts) q ↔ c.Exits p [a] q ∨ c.Exits (c.taken p [a]) ts q := by
  rw [h.exits_one, h.exits_rest hwf, ← and_or_left]
  simp only [Exits, h.row_cons, or_and_right, exists_or, and_assoc, exists_and_left,
    exists_eq_left]

/-- `a` and then the others leave the records they leave together. -/
theorem history_eq (hwf : c.WF) (h : c.Split p a ts da)
    (hl : c.Legal (c.taken p [a]).config) :
    (c.taken (c.taken p [a]) ts).history = (c.taken p (a :: ts)).history := by
  have hp1 := h.kept_one hwf hl
  obtain ⟨-, -, -, keyed2⟩ := hp1.stored c hwf (h.rest hwf).source (h.rest hwf).free
  obtain ⟨-, -, -, keyed0⟩ := h.kept.stored c hwf h.together.source h.together.free
  obtain ⟨g1, n1, -, -⟩ := c.taken_facts hwf h.kept h.one
  obtain ⟨g2, n2, -, -⟩ := c.taken_facts hwf hp1 (h.rest hwf)
  obtain ⟨g0, n0, -, -⟩ := c.taken_facts hwf h.kept h.together
  refine Record.ext_get? keyed2 keyed0 fun k => ?_
  cases hk : c.isHistory k
  · rw [n2 k hk, n1 k hk, n0 k hk]
  obtain ⟨q, hq⟩ := c.hist_parent hwf (c.lt_size_of_isHistory hk) hk
  by_cases h2 : c.Exits (c.taken p [a]) ts q
  · rw [(g2 k q hk hq).1 h2, (g0 k q hk hq).1 ((h.exits_cons hwf q).2 (Or.inr h2))]
    obtain ⟨-, i, d, hi, hqd⟩ := (h.exits_rest hwf q).1 h2
    -- The states below `q` lie inside the same domain, where nothing changed.
    rw [sorted_ext (a := c.recordOf (c.taken p [a]).config q k)
      (b := c.recordOf p.config q k) ?_ ?_ fun x => ?_]
    · unfold recordOf
      split <;> exact hp1.sorted.filter _
    · unfold recordOf
      split <;> exact h.kept.sorted.filter _
    · rw [c.mem_recordOf_iff, c.mem_recordOf_iff]
      refine and_congr_left fun hx => h.still hwf hi (c.inside_trans ?_ hqd)
      split at hx
      · exact hx.2
      · exact c.isDescendant_of_parent hwf hx
  · rw [(g2 k q hk hq).2 h2]
    by_cases h1 : c.Exits p [a] q
    · rw [(g1 k q hk hq).1 h1, (g0 k q hk hq).1 ((h.exits_cons hwf q).2 (Or.inl h1))]
    · rw [(g1 k q hk hq).2 h1,
        (g0 k q hk hq).2 fun h0 => ((h.exits_cons hwf q).1 h0).elim h1 h2]

/-- `a` enters the same states with the record all of them leave: the records
differ only where the domain of another row lies. -/
theorem enter_one (hwf : c.WF) (h : c.Split p a ts da) (x : Nat) :
    x ∈ (c.enterRow (c.taken p [a]).history {} (c.tr a, da)).states ↔
      x ∈ (c.enterRow (c.taken p (a :: ts)).history {} (c.tr a, da)).states := by
  obtain ⟨g1, -, f1, -⟩ := c.taken_facts hwf h.kept h.one
  obtain ⟨g0, -, f0, -⟩ := c.taken_facts hwf h.kept h.together
  by_cases hx : c.inside x da = true
  · refine c.enterRow_same hwf (h.record_one hwf) (f1 a da ((h.row_one a da).2 ⟨rfl, rfl⟩))
      (fun k q hk hq hne y hy => Bool.eq_false_iff.2 fun hyq => hne ?_) (fun _ _ => Iff.rfl) x hx
    rw [restores_eq, restores_eq]
    by_cases h1 : c.Exits p [a] q
    · rw [(g1 k q hk hq).1 h1, (g0 k q hk hq).1 ((h.exits_cons hwf q).2 (Or.inl h1))]
    · rw [(g1 k q hk hq).2 h1, (g0 k q hk hq).2 fun h0 => ?_]
      obtain ⟨-, i, d, hi, hqd⟩ := (h.exits_rest hwf q).1 (((h.exits_cons hwf q).1 h0).resolve_left h1)
      exact (h.apart hwf hi).disjoint c hy (c.inside_trans hyq hqd)
  · exact iff_of_false (fun h' => hx (h.inside_one hwf h')) fun h' => hx (c.enterRow_inside hwf
      (h.kept.stored c hwf h.together.source h.together.free).2.1
      (f0 a da ((h.row_cons a da).2 (Or.inl ⟨rfl, rfl⟩))) h')

/-- `a` has the same effective targets with the record all of them leave. -/
theorem eff_one (hwf : c.WF) (h : c.Split p a ts da) :
    c.effTargets (c.taken p (a :: ts)).history (c.tr a).targets =
      c.effTargets (c.taken p [a]).history (c.tr a).targets := by
  obtain ⟨g1, -, f1, -⟩ := c.taken_facts hwf h.kept h.one
  obtain ⟨g0, -, -, -⟩ := c.taken_facts hwf h.kept h.together
  have hf := f1 a da ((h.row_one a da).2 ⟨rfl, rfl⟩)
  refine c.eff_agree hwf (h.record_one hwf) _ _ _ (Call.top c hwf hf.1)
    fun k q hk hq hne y hy => Bool.eq_false_iff.2 fun hyq => hne ?_
  rw [restores_eq, restores_eq]
  by_cases h1 : c.Exits p [a] q
  · rw [(g1 k q hk hq).1 h1, (g0 k q hk hq).1 ((h.exits_cons hwf q).2 (Or.inl h1))]
  · rw [(g1 k q hk hq).2 h1, (g0 k q hk hq).2 fun h0 => ?_]
    obtain ⟨-, i, d, hi, hqd⟩ := (h.exits_rest hwf q).1 (((h.exits_cons hwf q).1 h0).resolve_left h1)
    exact (h.apart hwf hi).disjoint c (hf.2 y hy) (c.inside_trans hyq hqd)

end Split

/-- **A microstep, its first transition apart.** Taking the first transition
of a microstep alone, and then the others together, ends in the pair the
microstep ends in, when the first alone leads to a legal configuration; and
the others can still be taken together after it. -/
theorem microstep_split_of_legal (hwf : c.WF) {p : Pair} (hp : c.Kept p)
    {a : Nat} {ts : List Nat} (h : c.Together p (a :: ts))
    (hl : c.Legal (c.taken p [a]).config) :
    c.Together (c.taken p [a]) ts ∧ c.taken (c.taken p [a]) ts = c.taken p (a :: ts) := by
  obtain ⟨da, h⟩ := h.split c hwf hp
  have hp1 := h.kept_one hwf hl
  have rest := h.rest hwf
  refine ⟨rest, Pair.mk.injEq .. |>.mpr ⟨sorted_ext (hp1.stored c hwf rest.source rest.free).1
    (hp.stored c hwf h.together.source h.together.free).1 fun x => ?_, h.history_eq hwf hl⟩⟩
  refine ((c.taken_facts hwf hp1 rest).2.2.2 x).trans
    (Iff.trans ?_ ((c.taken_facts hwf hp h.together).2.2.2 x).symm)
  rw [h.mem_one hwf, h.history_eq hwf hl, h.enter_one hwf]
  simp only [h.row_rest hwf, h.row_cons]
  constructor
  · rintro (⟨⟨hx, hn⟩ | hx, hk⟩ | ⟨i, d, hi, hx⟩)
    · refine Or.inl ⟨hx, ?_⟩
      rintro i d (⟨rfl, rfl⟩ | hi)
      · exact hn
      · exact hk i d hi
    · exact Or.inr ⟨a, da, Or.inl ⟨rfl, rfl⟩, hx⟩
    · exact Or.inr ⟨i, d, Or.inr hi, hx⟩
  · rintro (⟨hx, hk⟩ | ⟨i, d, ⟨rfl, rfl⟩ | hi, hx⟩)
    · exact Or.inl ⟨Or.inl ⟨hx, hk a da (Or.inl ⟨rfl, rfl⟩)⟩, fun i d hi => hk i d (Or.inr hi)⟩
    · exact Or.inl ⟨Or.inr hx, fun j d hj => Bool.eq_false_iff.2 fun hxd =>
        (h.apart hwf hj).disjoint c (h.inside_one hwf ((h.enter_one hwf x).2 hx)) hxd⟩
    · exact Or.inr ⟨i, d, hi, hx⟩

/-- **A microstep, its first transition apart**, on a chart that is
`HistorySeparated`: `microstep_split_of_legal`, where every configuration is
legal. -/
theorem microstep_split (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (hp : c.Kept p)
    {a : Nat} {ts : List Nat} (h : c.Together p (a :: ts)) :
    c.Together (c.taken p [a]) ts ∧ c.taken (c.taken p [a]) ts = c.taken p (a :: ts) :=
  c.microstep_split_of_legal hwf hp h (hp.taken c hwf hsep
    (fun _ hi => List.mem_singleton.1 hi ▸ h.source a (List.mem_cons_self ..))
    (List.pairwise_singleton _ _)).legal

/-! ## The path of a microstep -/

/-- The pair the transition `t`, taken alone from `p`, leads to: `p` itself
when `t` has no target. -/
def moved (p : Pair) (t : Nat) : Pair :=
  if (c.tr t).targets.isEmpty then p else c.taken p [t]

/-- The moves out of a pair, each a transition and the pair it leads to:
every transition of every active state, taken alone, and none from a halted
pair. -/
def moves (p : Pair) : List (Nat × Pair) :=
  if c.halted p.config then []
  else p.config.flatMap fun s => (c.st s).transitions.map fun t => (t, c.moved p t)

/-- `Path p ts q`: the moves of `ts`, one after the other, lead from `p` to
`q`. -/
inductive Path : Pair → List Nat → Pair → Prop where
  | nil (p : Pair) : Path p [] p
  | cons {p q r : Pair} {t : Nat} {ts : List Nat} :
      (t, q) ∈ c.moves p → Path q ts r → Path p (t :: ts) r

variable {c}

theorem Path.append {p q r : Pair} {ts us : List Nat} (h1 : c.Path p ts q) (h2 : c.Path q us r) :
    c.Path p (ts ++ us) r := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h (ih h2)

variable (c)

theorem mem_moves {p q : Pair} {t : Nat} : (t, q) ∈ c.moves p ↔
    c.halted p.config = false ∧ (∃ s ∈ p.config, t ∈ (c.st s).transitions) ∧ q = c.moved p t := by
  unfold moves
  split
  · simp_all
  · simp_all only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, true_and, Bool.not_eq_true]
    constructor
    · rintro ⟨s, hs, t, ht, rfl, rfl⟩
      exact ⟨⟨s, hs, ht⟩, rfl⟩
    · rintro ⟨⟨s, hs, ht⟩, rfl⟩
      exact ⟨s, hs, t, ht, rfl, rfl⟩

theorem move_of_source (hwf : c.WF) {p : Pair} (hh : c.halted p.config = false) {t : Nat}
    (hs : (c.tr t).source ∈ p.config ∧ t < c.tsize) : (t, c.moved p t) ∈ c.moves p := by
  have := hwf.2.2 t hs.2
  simp only [transitionOk, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
  exact c.mem_moves.2 ⟨hh, ⟨_, hs.1, this.1.2⟩, rfl⟩

/-- The transitions without a target change neither the configuration nor
the record. -/
theorem taken_targeted {p : Pair} (hs : p.config.Pairwise (· < ·)) (ts : List Nat) :
    c.taken p ts = c.taken p (ts.filter fun t => !(c.tr t).targets.isEmpty) := by
  have hex : c.exitSet p.config p.history (ts.map c.tr) = c.exitSet p.config p.history
      ((ts.filter fun t => !(c.tr t).targets.isEmpty).map c.tr) := by
    unfold exitSet
    rw [List.foldl_map, List.foldl_map, List.foldl_filter]
    refine foldl_same fun acc t _ => ?_
    cases h : (c.tr t).targets.isEmpty <;> simp
  have hdom : (ts.map c.tr).filterMap (fun t =>
        if t.targets.isEmpty then none else (c.domain p.history t).map (t, ·)) =
      ((ts.filter fun t => !(c.tr t).targets.isEmpty).map c.tr).filterMap (fun t =>
        if t.targets.isEmpty then none else (c.domain p.history t).map (t, ·)) := by
    rw [List.filterMap_map, List.filterMap_map, List.filterMap_filter]
    congr 1
    funext t
    by_cases h : (c.tr t).targets = [] <;> simp [h]
  obtain ⟨m1, m2, m3⟩ := c.microstepCore_facts (Run.ofPair p) none ts
  obtain ⟨n1, n2, n3⟩ := c.microstepCore_facts (Run.ofPair p) none
    (ts.filter fun t => !(c.tr t).targets.isEmpty)
  have x2 := (c.exitStates_config (Run.ofPair p)
    (c.exitSet p.config p.history (ts.map c.tr)) (hs.imp Nat.ne_of_lt)).2.1 hs
  simp only [Run.ofPair] at m1 m2 m3 n1 n2 n3 x2
  rw [← hex] at n1 n2 n3
  rw [← hdom] at n2
  exact Pair.mk.injEq .. |>.mpr ⟨sorted_ext (m3 x2) (n3 x2) fun x => (m2 x).trans (n2 x).symm,
    m1.trans n1.symm⟩

theorem taken_nil {p : Pair} (hs : p.config.Pairwise (· < ·)) : c.taken p [] = p := by
  obtain ⟨m1, m2, m3⟩ := c.microstepCore_facts (Run.ofPair p) none []
  obtain ⟨x1, x2, x3⟩ := c.exitStates_config (Run.ofPair p) [] (hs.imp Nat.ne_of_lt)
  refine Pair.mk.injEq .. |>.mpr ⟨sorted_ext (m3 (x2 hs)) hs fun x => (m2 x).trans ?_, m1.trans x3⟩
  refine Iff.trans (or_congr (x1 x) (Iff.rfl (a := x ∈ ([] : List Nat)))) ?_
  simp [Run.ofPair]

/-- Rows whose domains are not the root leave a pair that is not halted so. -/
theorem halted_taken (hwf : c.WF) {p : Pair} (hp : c.Kept p)
    {ts : List Nat} (h : c.Together p ts) (hh : c.halted p.config = false)
    (hr : ∀ i d, c.Row p.history ts i d → ∃ a, d = .state a) :
    c.halted (c.taken p ts).config = false := by
  refine Bool.eq_false_iff.2 fun hh' => ?_
  obtain ⟨x, hx, hxf⟩ := List.any_eq_true.1 hh'
  obtain ⟨-, -, f, m⟩ := c.taken_facts hwf hp h
  rcases (m x).1 hx with ⟨hx, -⟩ | ⟨i, d, hi, hx⟩
  · exact absurd (List.any_eq_true.2 ⟨x, hx, hxf⟩) (by rw [← halted, hh]; simp)
  · have hin := c.enterRow_inside hwf (hp.stored c hwf h.source h.free).2.1 (f i d hi) hx
    obtain ⟨a, rfl⟩ := hr i d hi
    obtain ⟨q, hq, -⟩ := c.isDescendant_iff_parent.1 hin
    simp [hq] at hxf

/-! ## Moves the crate takes -/

/-- The crate takes the microstep of `ts` from `p`: it ends in a legal
configuration, and no row of it has a target below another one, each history
state replaced under the record the exits leave. The crate refuses every
other microstep as `StepError::IllegalEntry`. -/
def Accepts (p : Pair) (ts : List Nat) : Prop :=
  c.Legal (c.taken p ts).config ∧ ∀ i ∈ ts, c.nests (c.taken p ts).history (c.tr i).targets = false

/-- `Accepts` as a `Bool`. -/
def accepts (p : Pair) (ts : List Nat) : Bool :=
  c.legal (c.taken p ts).config && ts.all fun i => !c.nests (c.taken p ts).history (c.tr i).targets

theorem accepts_iff {p : Pair} {ts : List Nat} : c.accepts p ts = true ↔ c.Accepts p ts := by
  simp only [accepts, Accepts, Bool.and_eq_true, c.legal_iff, List.all_eq_true,
    Bool.not_eq_true']

theorem nests_nil (r : Record) : c.nests r [] = false := by
  have : c.effTargets r [] = [] := by simp [effTargets, histFuel, effTargetsAux]
  simp [nests, this]

/-- The moves out of a pair the crate's search takes: those that end in a
legal configuration, by a row without a target below another one. -/
def legalMoves (p : Pair) : List (Nat × Pair) :=
  (c.moves p).filter fun m => c.legal m.2.config && !c.nests m.2.history (c.tr m.1).targets

theorem mem_legalMoves {p : Pair} {m : Nat × Pair} :
    m ∈ c.legalMoves p ↔ m ∈ c.moves p ∧ c.Legal m.2.config ∧
      c.nests m.2.history (c.tr m.1).targets = false := by
  rw [legalMoves, List.mem_filter, Bool.and_eq_true, c.legal_iff, Bool.not_eq_true']

/-- `LegalPath p ts q`: the moves of `ts`, one after the other, lead from `p`
to `q`, each a move the crate takes. -/
inductive LegalPath : Pair → List Nat → Pair → Prop where
  | nil (p : Pair) : LegalPath p [] p
  | cons {p q r : Pair} {t : Nat} {ts : List Nat} :
      (t, q) ∈ c.legalMoves p → LegalPath q ts r → LegalPath p (t :: ts) r

variable {c}

theorem LegalPath.path {p q : Pair} {ts : List Nat} (h : c.LegalPath p ts q) : c.Path p ts q := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (c.mem_legalMoves.1 h).1 ih

theorem LegalPath.append {p q r : Pair} {ts us : List Nat} (h1 : c.LegalPath p ts q)
    (h2 : c.LegalPath q us r) : c.LegalPath p (ts ++ us) r := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h (ih h2)

variable (c)

/-- What a legal configuration holds below one of its compound states, or
below the root, is a legal configuration below it. -/
theorem Legal.below (hwf : c.WF) {cfg : List Nat} (h : c.Legal cfg) {d : Dom}
    (hd : ∀ a, d = .state a → a ∈ cfg ∧ c.isCompound a = true) : c.LegalBelow cfg d := by
  refine ⟨fun x hx _ => h.states x hx, fun x hx _ p hp => Or.inl (h.parent x hx p hp),
    fun x hx _ hc => h.compound x hx hc, fun x hx _ hp => h.parallel x hx hp, ?_⟩
  cases d with
  | root =>
    obtain ⟨x, hx, hxc, hu⟩ := h.root
    exact ⟨x, hxc, rfl, (c.mem_topLevel_iff.1 hx).2, fun y hy _ hyd =>
      hu y (c.mem_topLevel_iff.2 ⟨(h.states y hy).1, hyd⟩) hy⟩
  | state a =>
    obtain ⟨ha, hac⟩ := hd a rfl
    obtain ⟨x, hx, hxc, hu⟩ := h.compound a ha hac
    have hp := ((c.mem_childStates_iff hwf).1 hx).1
    exact ⟨x, hxc, c.isDescendant_of_parent hwf hp, hp, fun y hy _ hyd =>
      hu y ((c.mem_childStates_iff hwf).2 ⟨hyd, (h.states y hy).2⟩) hy⟩

/-- **A legal microstep passes through legal configurations.** When the
transitions of a microstep, taken together, lead to a legal configuration,
the first of them alone does. -/
theorem legal_first (hwf : c.WF) {p : Pair} (hp : c.Kept p) {a : Nat} {ts : List Nat}
    (h : c.Together p (a :: ts)) (hl : c.Legal (c.taken p (a :: ts)).config) :
    c.Legal (c.taken p [a]).config := by
  obtain ⟨da, h⟩ := h.split c hwf hp
  obtain ⟨-, -, f0, m0⟩ := c.taken_facts hwf hp h.together
  have hact := (c.domain_active hwf hp.legal (h.one.source a (List.mem_singleton.2 rfl)).1 h.domain).1
  refine c.legal_after hwf hp.legal (D := [da])
    (E := (c.enterRow (c.taken p [a]).history {} (c.tr a, da)).states)
    (fun d1 h1 d2 h2 => Or.inl ((List.mem_singleton.1 h1).trans (List.mem_singleton.1 h2).symm))
    (fun d hd => List.mem_singleton.1 hd ▸ hact)
    (fun x hx => ⟨da, List.mem_singleton.2 rfl, h.inside_one hwf hx⟩) (fun d hd => ?_)
    fun x => by simp only [h.mem_one hwf, List.mem_singleton, forall_eq]
  rw [List.mem_singleton.1 hd]
  refine (hl.below c hwf (d := da) fun b hb => ⟨(m0 b).2 (Or.inl ⟨(hact b hb).1,
    fun i d hi => ?_⟩), (hact b hb).2⟩).congr c hwf fun x hx => ?_
  · rcases (h.row_cons i d).1 hi with ⟨-, rfl⟩ | hi
    · subst hb
      exact c.not_desc_self b
    · obtain ⟨a1, a2, e1, rfl, -, h12, -⟩ := h.apart hwf hi
      rw [hb] at e1
      cases e1
      exact h12
  · rw [m0, h.enter_one hwf]
    constructor
    · rintro (⟨-, hk⟩ | ⟨i, d, hi, hxi⟩)
      · simp [hk a da ((h.row_cons a da).2 (Or.inl ⟨rfl, rfl⟩))] at hx
      · rcases (h.row_cons i d).1 hi with ⟨rfl, rfl⟩ | hi'
        · exact hxi
        · exact absurd (c.enterRow_inside hwf
            (hp.stored c hwf h.together.source h.together.free).2.1 (f0 i d hi) hxi)
            ((h.apart hwf hi').disjoint c hx)
    · exact fun hxi => Or.inr ⟨a, da, (h.row_cons a da).2 (Or.inl ⟨rfl, rfl⟩), hxi⟩

/-- Transitions a microstep can take together are a path of moves, in any
order the microstep holds them, to the pair the microstep ends in, when that
pair is legal; and the crate takes each move of the path exactly when no row
of the microstep has a target below another one. -/
theorem together_paths (hwf : c.WF) : ∀ {ts : List Nat} {p : Pair},
    c.Kept p → c.Together p ts → (ts ≠ [] → c.halted p.config = false) →
      c.Legal (c.taken p ts).config → c.Path p ts (c.taken p ts) ∧
        ((∀ i ∈ ts, c.nests (c.taken p ts).history (c.tr i).targets = false) ↔
          c.LegalPath p ts (c.taken p ts))
  | [], p, hp, _, _, _ => by
    rw [c.taken_nil hp.sorted]
    exact ⟨.nil p, fun _ => .nil p, fun _ _ hi => by cases hi⟩
  | a :: ts, p, hp, h, hh, hl => by
    have hmem : a ∈ a :: ts := List.mem_cons_self ..
    have hh := hh (List.cons_ne_nil _ _)
    have one : c.Together p [a] := ⟨fun i hi => List.mem_singleton.1 hi ▸ h.targets a hmem,
      fun i hi => List.mem_singleton.1 hi ▸ h.source a hmem, List.pairwise_singleton _ _⟩
    have hl1 := c.legal_first hwf hp h hl
    obtain ⟨rest, e⟩ := c.microstep_split_of_legal hwf hp h hl1
    have hmove := c.move_of_source hwf hh (h.source a hmem)
    rw [moved, ite_eq_right (by simpa using h.targets a hmem)] at hmove
    obtain ⟨da, hs⟩ := h.split c hwf hp
    have h1 : c.nests (c.taken p (a :: ts)).history (c.tr a).targets =
        c.nests (c.taken p [a]).history (c.tr a).targets := by
      unfold nests
      rw [hs.eff_one hwf]
    have on : ts ≠ [] → c.halted (c.taken p [a]).config = false := fun hne =>
      c.halted_taken hwf hp one hh fun i d hi => by
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
        have hb' := List.mem_cons_of_mem a hb
        obtain ⟨d', hd'⟩ := c.exists_domain hwf p.history (h.source b hb').2 (h.targets b hb')
        obtain ⟨hi1, hi2⟩ := hi
        cases List.mem_singleton.1 hi1
        obtain ⟨a1, -, e1, -⟩ := (List.pairwise_cons.1 (h.apart c hwf hp)).1 b hb d d' hi2 hd'
        exact ⟨a1, e1⟩
    rw [← e] at hl
    have g := together_paths hwf (hp.taken_of_legal c hwf one.source one.free hl1) rest on hl
    rw [e] at g
    refine ⟨.cons hmove g.1, fun hn => .cons (c.mem_legalMoves.2 ⟨hmove, hl1, h1 ▸ hn a hmem⟩)
      (g.2.1 fun i hi => hn i (List.mem_cons_of_mem _ hi)), fun hpath => ?_⟩
    cases hpath with
    | cons hm hrest =>
      obtain ⟨hm, -, hn⟩ := c.mem_legalMoves.1 hm
      obtain rfl := (c.mem_moves.1 hm).2.2.trans (c.mem_moves.1 hmove).2.2.symm
      exact List.forall_mem_cons.2 ⟨h1.trans hn, g.2.2 hrest⟩

/-- The transitions of `ts` one by one: those without a target first, then
the others, both in the order of `ts`. -/
def oneByOne (ts : List Nat) : List Nat :=
  (ts.filter fun t => (c.tr t).targets.isEmpty) ++ ts.filter fun t => !(c.tr t).targets.isEmpty

/-- **A microstep that ends in a legal configuration is a path of moves**, one
for each transition it takes, on any well-formed chart: from a kept pair that
has not halted, the transitions without a target first, then the others in
the order the microstep takes them, lead one by one to the pair the microstep
ends in. When the crate takes the microstep, it takes each of the moves. -/
theorem microstep_paths (hwf : c.WF) {p : Pair} (kept : c.Kept p)
    (hh : c.halted p.config = false) (g : Guards) (ev : Option String)
    (hl : c.Legal (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).config) :
    c.Path p (c.oneByOne (c.select g p.config p.history ev))
        (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).pair ∧
      (c.Accepts p (c.select g p.config p.history ev) →
        c.LegalPath p (c.oneByOne (c.select g p.config p.history ev))
          (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).pair) := by
  have hsrc := fun i (hi : i ∈ c.select g p.config p.history ev) =>
    c.select_source hwf kept.legal hi
  have hl' : c.Legal (c.taken p (c.select g p.config p.history ev)).config := hl
  unfold Accepts
  rw [c.taken_targeted kept.sorted] at hl'
  rw [c.microstepCore_taken, c.taken_targeted kept.sorted]
  have stay : ∀ ts : List Nat, (∀ t ∈ ts, (c.tr t).targets.isEmpty = true ∧
      (c.tr t).source ∈ p.config ∧ t < c.tsize) → c.LegalPath p ts p := by
    intro ts
    induction ts with
    | nil => exact fun _ => .nil p
    | cons t ts ih =>
      intro h
      obtain ⟨h0, hs⟩ := h t (List.mem_cons_self ..)
      have := c.move_of_source hwf hh hs
      rw [moved, ite_eq_left h0] at this
      refine .cons (c.mem_legalMoves.2 ⟨this, kept.legal, ?_⟩)
        (ih fun t ht => h t (List.mem_cons_of_mem _ ht))
      rw [List.isEmpty_iff.1 h0]
      exact c.nests_nil _
  have stay := stay _ fun t ht =>
    ⟨(List.mem_filter.1 ht).2, hsrc t (List.mem_filter.1 ht).1⟩
  have g := c.together_paths hwf kept
    ⟨fun i hi => by simpa using (List.mem_filter.1 hi).2,
      fun i hi => hsrc i (List.mem_filter.1 hi).1,
      (c.select_conflictFree g _ _ ev).filter _⟩ (fun _ => hh) hl'
  exact ⟨stay.path.append g.1, fun hn =>
    stay.append (g.2.1 fun i hi => hn.2 i (List.mem_filter.1 hi).1)⟩

/-- **A microstep is a path of moves**, one for each transition it takes:
from a pair a run reaches that has not halted, the transitions without a
target first, then the others in the order the microstep takes them, lead
one by one to the pair the microstep ends in. -/
theorem microstep_path (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (hp : c.Reaches p)
    (hh : c.halted p.config = false) (g : Guards) (ev : Option String) :
    c.Path p (c.oneByOne (c.select g p.config p.history ev))
      (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).pair :=
  have kept := hp.kept c hwf hsep
  (c.microstep_paths hwf kept hh g ev (c.microstep_good hwf hsep kept.legal kept.sorted
    kept.record kept.nested ev (fun _ hi => c.select_source hwf kept.legal hi)
    (c.select_conflictFree g _ _ ev)).1).1

/-- **A microstep that takes one transition is one move.** -/
theorem microstep_move (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (hp : c.Reaches p)
    (hh : c.halted p.config = false) {g : Guards} {ev : Option String} {t : Nat}
    (ht : c.select g p.config p.history ev = [t]) :
    (t, (c.microstepCore (Run.ofPair p) ev [t]).pair) ∈ c.moves p := by
  have := c.microstep_path hwf hsep hp hh g ev
  rw [ht] at this
  have e : c.oneByOne [t] = [t] := by
    unfold oneByOne
    cases h : (c.tr t).targets.isEmpty <;> simp [h]
  rw [e] at this
  cases this with
  | cons h h' =>
    cases h'
    exact h

/-- Every pair a run reaches is at the end of a path of moves from the first
entry. -/
theorem reaches_path (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (hp : c.Reaches p) :
    ∃ ts, c.Path c.firstEntry.pair ts p := by
  induction hp with
  | first => exact ⟨[], .nil _⟩
  | micro g ev hp hh _ ih =>
    obtain ⟨ts, h⟩ := ih
    exact ⟨_, h.append (c.microstep_path hwf hsep hp hh g ev)⟩

/-- A path of moves keeps what a run keeps. -/
theorem Path.kept (hwf : c.WF) (hsep : c.HistorySeparated) {p q : Pair} {ts : List Nat}
    (h : c.Path p ts q) (hp : c.Kept p) : c.Kept q := by
  induction h with
  | nil => exact hp
  | cons h _ ih =>
    refine ih ?_
    obtain ⟨-, ⟨s, hs, ht⟩, rfl⟩ := c.mem_moves.1 h
    unfold moved
    split
    · exact hp
    · obtain ⟨hlt, e⟩ := c.trans_facts hwf (hp.legal.states s hs).1 ht
      exact hp.taken c hwf hsep (fun i hi => by cases List.mem_singleton.1 hi; exact ⟨e ▸ hs, hlt⟩)
        (List.pairwise_singleton _ _)

end Chart
end ScxmlCore
