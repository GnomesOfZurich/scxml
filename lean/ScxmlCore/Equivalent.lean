import ScxmlCore.Relisted
import ScxmlCore.Flatten

/-!
# Two charts that differ in the order of children alone

The crate's `diff` matches the children of a state by id, and
`is_equivalent` is an empty `diff`: two charts with the same children in
another order are equal unless `diff` finds that the order decides
something. `Chart.equivalent c d` is that comparison on two resolved charts.
It matches the states by id and the transitions of each state by their
place among them, asks that all they hold agree, and asks for the order

- of the regions of a parallel state,
- of the first child of a compound state where a default reads it,
- of two history states of one parent whose defaults both raise events,
- of any two states that can be active together, and of their transitions
  that raise events.

`Chart.equivalent_steps` says that two such charts take the same steps for as
long as the configurations are legal, on every well-formed chart, and that a
microstep of one ends in an illegal configuration where that of the other
does; `Chart.alike_steps` (`ScxmlCore/Refusal.lean`) says that the
interpreter refuses both or neither. `Chart.equivalent_runs` says of whole
runs what `Chart.equivalent_steps` says of one step. Both ask that the lists
that name states agree in order; `Chart.alike` leaves that order out, and
`Chart.alike_runs` says that such charts make the same runs when both are
`Chart.HistorySeparated`, and `Chart.alike_runs_of_apart` when what their runs
enter is apart. `aboveRegion` in `ScxmlCore/Examples.lean` shows that legal
configurations are not enough there.
-/

namespace ScxmlCore
namespace Chart

/-- Whether some legal configuration may hold both states: neither is a
history state, and they are one state, one is below the other, or their
nearest common ancestor is a parallel state. -/
def together (c : Chart) (a b : Nat) : Bool :=
  !c.isHistory a && !c.isHistory b &&
    (a == b || c.isDescendant a b || c.isDescendant b a || c.commonParallel a b)

/-- The list as a function on every number: past its end each number is
itself. -/
def byList (l : List Nat) (i : Nat) : Nat := l.getD i i

/-- `l` lists each number below `n` once. -/
def lists (n : Nat) (l : List Nat) : Bool :=
  l.length == n && l.all (· < n) && (List.range n).all l.contains && decide l.Nodup

/-- The state `s` of `c` and the state `φ s` of `d` hold the same. -/
def SameState (c d : Chart) (φ τ : Nat → Nat) (s : Nat) : Prop :=
  (d.st (φ s)).id = (c.st s).id ∧ (d.st (φ s)).kind = (c.st s).kind ∧
  (d.st (φ s)).parent = (c.st s).parent.map φ ∧
  (c.st s).parent.all (fun p => φ p < φ s) = true ∧
  ((d.st (φ s)).children).isPerm ((c.st s).children.map φ) = true ∧
  (c.isParallel s = true → d.childStates (φ s) = (c.childStates s).map φ) ∧
  (d.st (φ s)).initial = (c.st s).initial.map φ ∧
  (c.isHistory s = true → (d.historyDefault (φ s)).1 = (c.historyDefault s).1.map φ) ∧
  (d.historyDefault (φ s)).2 = (c.historyDefault s).2 ∧
  (d.st (φ s)).onEntry = (c.st s).onEntry ∧ (d.st (φ s)).onExit = (c.st s).onExit ∧
  (d.st (φ s)).initialRaises = (c.st s).initialRaises ∧
  (d.st (φ s)).transitions = (c.st s).transitions.map τ

/-- The transition `t` of `c` and the transition `τ t` of `d` hold the
same. -/
def SameRow (c d : Chart) (φ τ : Nat → Nat) (t : Nat) : Prop :=
  (d.tr (τ t)).source = φ (c.tr t).source ∧ (d.tr (τ t)).descriptors = (c.tr t).descriptors ∧
  (d.tr (τ t)).guard = (c.tr t).guard ∧ (d.tr (τ t)).targets = (c.tr t).targets.map φ ∧
  (d.tr (τ t)).raises = (c.tr t).raises ∧
  (c.isCompound (c.tr t).source = true → (d.tr (τ t)).type = (c.tr t).type)

/-- Where `φ` and `τ` must keep the order of the states `a` and `b` and of
their transitions. -/
def SameOrder (c : Chart) (φ τ : Nat → Nat) (a b : Nat) : Prop :=
  (a < b → c.together a b = true → φ a < φ b) ∧
  (a < b → c.parent a = c.parent b → (c.historyDefault a).2 ≠ [] →
    (c.historyDefault b).2 ≠ [] → φ a < φ b) ∧
  (c.together a b = true → ((c.st a).transitions.all fun t => (c.st b).transitions.all fun u =>
    decide (t < u → (c.tr t).raises ≠ [] → (c.tr u).raises ≠ [] → τ t < τ u)) = true)

instance (c d : Chart) (φ τ : Nat → Nat) (s : Nat) : Decidable (SameState c d φ τ s) := by
  unfold SameState
  exact inferInstance

instance (c d : Chart) (φ τ : Nat → Nat) (t : Nat) : Decidable (SameRow c d φ τ t) := by
  unfold SameRow
  exact inferInstance

instance (c : Chart) (φ τ : Nat → Nat) (a b : Nat) : Decidable (SameOrder c φ τ a b) := by
  unfold SameOrder
  exact inferInstance

/-- The two charts are the same when the state `i` of `c` is matched with the
state `fs[i]` of `d`, and the transition `j` with the transition `ts[j]`. -/
def Matched (c d : Chart) (fs ts : List Nat) : Prop :=
  d.size = c.size ∧ lists c.size fs = true ∧ lists c.tsize ts = true ∧
  d.initial = c.initial.map (byList fs) ∧
  (∀ s, s < c.size → SameState c d (byList fs) (byList ts) s) ∧
  (∀ t, t < c.tsize → SameRow c d (byList fs) (byList ts) t) ∧
  ∀ a, a < c.size → ∀ b, b < c.size → SameOrder c (byList fs) (byList ts) a b

instance (c d : Chart) (fs ts : List Nat) : Decidable (Matched c d fs ts) := by
  unfold Matched
  exact inferInstance

/-- For each state of `c`, the state of `d` with its id. -/
def matchedStates (c d : Chart) : List Nat :=
  c.states.toList.map fun s => d.states.toList.findIdx (·.id == s.id)

/-- For each transition of `c`, the transition of `d` at the same place among
those of the state matched with its source. -/
def matchedRows (c d : Chart) : List Nat :=
  (List.range c.tsize).map fun t =>
    let s := (c.tr t).source
    (d.st (byList (c.matchedStates d) s)).transitions.getD ((c.st s).transitions.idxOf t) d.tsize

/-- What the crate's `is_equivalent` compares, on resolved charts. -/
def equivalent (c d : Chart) : Bool :=
  decide (Matched c d (c.matchedStates d) (c.matchedRows d))

/-- Whether the two charts are equivalent but for the order of the lists that
name states: `resolve` puts each in document order, so a history state that
moves past a state named beside it moves in the list too. The lists of `d`
are read in the order `c` gives their ids. -/
def alike (c d : Chart) : Bool :=
  c.equivalent (d.listedBy fun s => c.states.toList.findIdx (·.id == (d.st s).id))

/-! ## A legal configuration and its image -/

namespace Renames

variable {c d : Chart} {φ τ : Nat → Nat} (R : Renames c d φ τ)
include R

theorem topLevel_image : Image φ d.topLevel c.topLevel := by
  intro x
  obtain ⟨y, rfl⟩ := R.onto x
  rw [d.mem_topLevel_iff, R.lt, R.parent]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y, c.mem_topLevel_iff.2 ⟨h1, by simpa using h2⟩, rfl⟩
  · rintro ⟨z, hz, e⟩
    obtain rfl := R.inj _ _ e
    obtain ⟨h1, h2⟩ := c.mem_topLevel_iff.1 hz
    exact ⟨h1, by rw [h2]; rfl⟩

/-- Of a list of states and its image, some one is held by the configuration
alone exactly when some one of the image is. -/
theorem one_iff {l' l cfg' cfg : List Nat} (hl : Image φ l' l) (hcfg : Image φ cfg' cfg) :
    (∃ x ∈ l', x ∈ cfg' ∧ ∀ y ∈ l', y ∈ cfg' → y = x) ↔
      ∃ x ∈ l, x ∈ cfg ∧ ∀ y ∈ l, y ∈ cfg → y = x := by
  constructor
  · rintro ⟨x, hx, hc, h⟩
    obtain ⟨z, hz, rfl⟩ := (hl _).1 hx
    exact ⟨z, hz, (hcfg.mem R.inj).1 hc, fun y hy hyc =>
      R.inj _ _ (h _ ((hl.mem R.inj).2 hy) ((hcfg.mem R.inj).2 hyc))⟩
  · rintro ⟨x, hx, hc, h⟩
    refine ⟨φ x, (hl.mem R.inj).2 hx, (hcfg.mem R.inj).2 hc, fun y hy hyc => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (hl _).1 hy
    rw [h z hz ((hcfg.mem R.inj).1 hyc)]

/-- A configuration is legal in one chart exactly when its image is in the
other. -/
theorem legal_iff {cfg' cfg : List Nat} (h : Image φ cfg' cfg) :
    d.Legal cfg' ↔ c.Legal cfg := by
  have hm : ∀ {x}, φ x ∈ cfg' ↔ x ∈ cfg := h.mem R.inj
  have hall : ∀ {P : Nat → Prop}, (∀ x ∈ cfg', P x) ↔ ∀ x ∈ cfg, P (φ x) := fun {P} =>
    ⟨fun H x hx => H _ (hm.2 hx), fun H x hx => by
      obtain ⟨y, hy, rfl⟩ := (h x).1 hx
      exact H y hy⟩
  have hsub : ∀ s, (∀ x ∈ d.childStates (φ s), x ∈ cfg') ↔ ∀ x ∈ c.childStates s, x ∈ cfg :=
    fun s => ⟨fun H x hx => hm.1 (H _ (((R.childStates_image s).mem R.inj).2 hx)),
      fun H x hx => by
        obtain ⟨y, hy, rfl⟩ := (R.childStates_image s x).1 hx
        exact hm.2 (H y hy)⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun x hx => ?_, fun x hx p hp => ?_, fun s hs hk => ?_, fun s hs hk => ?_, ?_⟩
    · have := hall.1 h1 x hx
      rwa [R.lt, R.isHistory_eq] at this
    · exact hm.1 (hall.1 h2 x hx (φ p) (by rw [R.parent, hp]; rfl))
    · exact (R.one_iff (R.childStates_image s) h).1
        (hall.1 h3 s hs (by rwa [R.isCompound_eq]))
    · exact (hsub s).1 (hall.1 h4 s hs (by rwa [R.isParallel_eq]))
    · exact (R.one_iff R.topLevel_image h).1 h5
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨hall.2 fun x hx => ?_, hall.2 fun x hx p hp => ?_, hall.2 fun s hs hk => ?_,
      hall.2 fun s hs hk => ?_, ?_⟩
    · rw [R.lt, R.isHistory_eq]
      exact h1 x hx
    · rw [R.parent] at hp
      cases hq : c.parent x with
      | none => simp [hq] at hp
      | some q =>
        rw [hq] at hp
        cases hp
        exact hm.2 (h2 x hx q hq)
    · exact (R.one_iff (R.childStates_image s) h).2 (h3 s hs (by rwa [R.isCompound_eq] at hk))
    · exact (hsub s).2 (h4 s hs (by rwa [R.isParallel_eq] at hk))
    · exact (R.one_iff R.topLevel_image h).2 h5

omit R in
theorem enterStates_image {run' run : Run} (hcfg : Image φ run'.config run.config)
    {e' e : Entering} (he : Sees φ e' e) :
    Image φ (d.enterStates run' e').config (c.enterStates run e).config := by
  intro x
  rw [(d.enterStates_config run' e').1, hcfg x, he.states x]
  constructor
  · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
    · exact ⟨y, ((c.enterStates_config run _).1 y).2 (.inl hy), e⟩
    · exact ⟨y, ((c.enterStates_config run _).1 y).2 (.inr hy), e⟩
  · rintro ⟨y, hy, e⟩
    rcases ((c.enterStates_config run _).1 y).1 hy with hy | hy
    · exact .inl ⟨y, hy, e⟩
    · exact .inr ⟨y, hy, e⟩

theorem firstEntry_image (hc : c.WF) : Image φ d.firstEntry.config c.firstEntry.config :=
  enterStates_image (run' := { config := [], history := [] })
    (run := { config := [], history := [] }) (fun x => by simp) (R.firstSet_sees hc)

theorem microstepCore_image (hc : c.WF) {run' run : Run} (h : Follows φ τ run' run)
    (hk : ∀ a ∈ run.config, ∀ b ∈ run.config, a < b → φ a < φ b) (g : Guards)
    (ev ev' : Option String) :
    Image φ (d.microstepCore run' ev' (d.select g run'.config run'.history ev)).config
      (c.microstepCore run ev' (c.select g run.config run.history ev)).config := by
  rw [h.config, R.select_eq hc h.history]
  have hlist : Listed c (c.select g run.config run.history ev) := fun t ht => by
    obtain ⟨-, -, a, -, h⟩ := select_from ht
    exact ⟨a, h⟩
  generalize c.select g run.config run.history ev = ts at *
  obtain ⟨hexit, he⟩ := R.exit_entry hc h hk hlist
  have hx := (R.exitStates_follows hc h (c.exitSet run.config run.history (ts.map c.tr))).config
  intro x
  rw [(d.microstepCore_facts run' ev' _).2.1, hexit, hx]
  have hmem := (c.microstepCore_facts run ev' ts).2.1
  constructor
  · rintro (hx | hx)
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact ⟨y, (hmem y).2 (.inl hy), e⟩
    · rw [← hexit] at hx
      obtain ⟨y, hy, e⟩ := (he.states x).1 hx
      exact ⟨y, (hmem y).2 (.inr hy), e⟩
  · rintro ⟨y, hy, e⟩
    rcases (hmem y).1 hy with hy | hy
    · exact .inl (List.mem_map.2 ⟨y, hy, e⟩)
    · rw [← hexit]
      exact .inr ((he.states x).2 ⟨y, hy, e⟩)

/-- **The two charts take the same steps for as long as the configurations
are legal.** The first entry of one is legal exactly when that of the other
is, and then they are the same. From a legal configuration a run of `c`
reaches, and the same one of `d`, the two select the same transitions for
any guards and event, a microstep of one ends in a legal configuration
exactly when that of the other does, and then they are the same. `hk` says
that `φ` and `τ` keep the order of what a legal configuration holds. -/
theorem steps (hc : c.WF) (hk : ∀ cfg, c.Legal cfg → KeepsOrder c φ τ cfg) :
    (d.Legal d.firstEntry.config ↔ c.Legal c.firstEntry.config) ∧
    (c.Legal c.firstEntry.config → Follows φ τ d.firstEntry c.firstEntry) ∧
    ∀ {run' run : Run}, Follows φ τ run' run → c.Legal run.config →
      ∀ (g : Guards) (ev ev' : Option String),
        d.select g run'.config run'.history ev =
          (c.select g run.config run.history ev).map τ ∧
        (d.Legal (d.microstepCore run' ev' (d.select g run'.config run'.history ev)).config ↔
          c.Legal (c.microstepCore run ev' (c.select g run.config run.history ev)).config) ∧
        (c.Legal (c.microstepCore run ev' (c.select g run.config run.history ev)).config →
          Follows φ τ (d.microstepCore run' ev' (d.select g run'.config run'.history ev))
            (c.microstepCore run ev' (c.select g run.config run.history ev))) :=
  ⟨R.legal_iff (R.firstEntry_image hc),
    fun h => R.firstEntry_follows hc (hk _ h).states,
    fun h hl g ev ev' => ⟨by rw [h.config, R.select_eq hc h.history],
      R.legal_iff (R.microstepCore_image hc h (hk _ hl).states g ev ev'),
      fun h' => R.microstepCore_follows hc h (hk _ hl) g ev ev' (hk _ h').states⟩⟩

end Renames

/-! ## Matched charts are one chart, its states renamed -/

section matched

variable {c d : Chart} {fs ts : List Nat}

theorem byList_out {l : List Nat} {i : Nat} (h : ¬i < l.length) : byList l i = i := by
  simp [byList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem lists_spec {n : Nat} {l : List Nat} (h : lists n l = true) :
    (∀ i, byList l i < n ↔ i < n) ∧ (∀ a b, byList l a = byList l b → a = b) ∧
      ∀ x, ∃ y, byList l y = x := by
  simp only [lists, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hlen, hlt⟩, hall⟩, hnd⟩ := h
  have hin : ∀ {i}, (hi : i < l.length) → byList l i = l[i] := fun hi => by
    simp [byList, List.getD_eq_getElem?_getD, hi]
  have hsize : ∀ i, byList l i < n ↔ i < n := fun i => by
    by_cases hi : i < l.length
    · rw [hin hi]
      exact ⟨fun _ => hlen ▸ hi, fun _ => hlt _ (List.getElem_mem hi)⟩
    · rw [byList_out hi]
  refine ⟨hsize, fun a b e => ?_, fun x => ?_⟩
  · have hab : a < n ↔ b < n := by rw [← hsize a, ← hsize b, e]
    by_cases ha : a < l.length
    · have hb : b < l.length := hlen ▸ hab.1 (hlen ▸ ha)
      rw [hin ha, hin hb] at e
      exact (hnd.getElem_inj).1 e
    · have hb : ¬b < l.length := fun hb => ha (hlen ▸ hab.2 (hlen ▸ hb))
      rwa [byList_out ha, byList_out hb] at e
  · by_cases hx : x < n
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hall x hx)
      exact ⟨i, by rw [hin hi, e]⟩
    · exact ⟨x, byList_out (hlen ▸ hx)⟩

theorem Matched.renames (hc : c.WF) (h : Matched c d fs ts) :
    Renames c d (byList fs) (byList ts) := by
  obtain ⟨hsize, hfs, hts, hinit, hst, htr, hord⟩ := h
  obtain ⟨flt, finj, fonto⟩ := lists_spec hfs
  obtain ⟨-, tinj, -⟩ := lists_spec hts
  have hs : ∀ s, SameState c d (byList fs) (byList ts) s := fun s => by
    by_cases h : s < c.size
    · exact hst s h
    · have h' : ¬byList fs s < d.size := by rwa [hsize, flt]
      have e1 := c.st_default h
      have e2 := d.st_default h'
      have hk : c.kind s = .atomic := by simp only [kind, e1]; rfl
      refine ⟨by rw [e1, e2], by rw [e1, e2], by rw [e1, e2]; rfl, by rw [e1]; rfl,
        by rw [e1, e2]; rfl, fun hp => ?_, by rw [e1, e2]; rfl, fun hp => ?_, ?_, by rw [e1, e2],
        by rw [e1, e2], by rw [e1, e2], by rw [e1, e2]; rfl⟩
      · simp [isParallel, hk] at hp
      · simp [isHistory, hk] at hp
      · rw [historyDefault, historyDefault, e1, e2]
        rfl
  have ht : ∀ s, ∀ t ∈ (c.st s).transitions, SameRow c d (byList fs) (byList ts) t := by
    intro s t ht
    exact htr t (c.trans_facts hc (Embeds.lt_size_of_transition ht) ht).1
  exact {
    inj := finj
    tinj := tinj
    onto := fonto
    lt := fun s => by rw [hsize, flt]
    size := hsize
    id := fun s => (hs s).1
    kind := fun s => (hs s).2.1
    parent := fun s => (hs s).2.2.1
    up := fun s p hp => by
      have := (hs s).2.2.2.1
      rw [show (c.st s).parent = some p from hp] at this
      simpa using this
    children := fun s => List.isPerm_iff.1 (hs s).2.2.2.2.1
    regions := fun s => (hs s).2.2.2.2.2.1
    first := hinit
    initial := fun s => (hs s).2.2.2.2.2.2.1
    default := fun s => (hs s).2.2.2.2.2.2.2.1
    content := fun s => (hs s).2.2.2.2.2.2.2.2.1
    contentOrder := fun a b hab hp h1 h2 => by
      have lt : ∀ {x}, (c.historyDefault x).2 ≠ [] → x < c.size := fun {x} hx => by
        refine Classical.byContradiction fun hn => hx ?_
        rw [historyDefault, c.st_default hn]
        rfl
      exact (hord a (lt h1) b (lt h2)).2.1 hab hp h1 h2
    onEntry := fun s => (hs s).2.2.2.2.2.2.2.2.2.1
    onExit := fun s => (hs s).2.2.2.2.2.2.2.2.2.2.1
    initialRaises := fun s => (hs s).2.2.2.2.2.2.2.2.2.2.2.1
    transitions := fun s => (hs s).2.2.2.2.2.2.2.2.2.2.2.2
    source := fun s t h => (ht s t h).1
    descriptors := fun s t h => (ht s t h).2.1
    guard := fun s t h => (ht s t h).2.2.1
    targets := fun s t h => (ht s t h).2.2.2.1
    raises := fun s t h => (ht s t h).2.2.2.2.1
    type := fun s t h => (ht s t h).2.2.2.2.2 }

theorem Legal.together (hc : c.WF) {cfg : List Nat} (h : c.Legal cfg) {a b : Nat} (ha : a ∈ cfg)
    (hb : b ∈ cfg) : c.together a b = true := by
  unfold Chart.together
  rw [(h.states a ha).2, (h.states b hb).2]
  by_cases h1 : c.isDescendant a b = true
  · simp [h1]
  by_cases h2 : c.isDescendant b a = true
  · simp [h2]
  by_cases h3 : a = b
  · simp [h3]
  · simp [(h.apart hc ha hb (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h2) h3).2.2]

theorem Matched.keepsOrder (hc : c.WF) (h : Matched c d fs ts) {cfg : List Nat}
    (hl : c.Legal cfg) : KeepsOrder c (byList fs) (byList ts) cfg := by
  obtain ⟨-, -, -, -, -, -, hord⟩ := h
  have up : ∀ x ∈ cfg, ∀ a ∈ x :: c.ancestors x, a ∈ cfg := fun x hx a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hx
    · exact hl.ancestor hx ha
  refine ⟨fun a ha b hb hab => ?_, fun x hx y hy a ha b hb => ?_⟩
  · exact (hord a (hl.states a ha).1 b (hl.states b hb).1).1 hab (hl.together hc ha hb)
  · have ha := up x hx a ha
    have hb := up y hy b hb
    have := (hord a (hl.states a ha).1 b (hl.states b hb).1).2.2 (hl.together hc ha hb)
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact fun t ht u hu => this t ht u hu

/-- Two charts that are equivalent are one chart, its states renamed, and the
renaming keeps the order of what a legal configuration holds. -/
theorem equivalent_renames (hc : c.WF) (h : c.equivalent d = true) :
    Renames c d (byList (c.matchedStates d)) (byList (c.matchedRows d)) ∧
      ∀ cfg, c.Legal cfg →
        KeepsOrder c (byList (c.matchedStates d)) (byList (c.matchedRows d)) cfg :=
  have h := of_decide_eq_true h
  ⟨h.renames hc, fun _ => h.keepsOrder hc⟩

/-- **Two charts that are equivalent make the same runs**, when every
configuration a run of the first reaches is legal: `Chart.reaches_legal` says
so of a chart that is `Chart.HistorySeparated`, and
`Chart.reaches_legal_of_graph` of one whose graph is complete and holds legal
configurations only. For the same guards, bound and events, macrostep by
macrostep, the runs hold the same ids in the same order, and are the same
but for the positions. -/
theorem equivalent_runs (hc : c.WF) (h : c.equivalent d = true)
    (hl : ∀ p, c.Reaches p → c.Legal p.config) (g : Guards) (bound : Nat)
    (events : List (Guards × String)) :
    (d.runs g bound events).length = (c.runs g bound events).length ∧
      ∀ (i : Nat) (r' r : Run), (d.runs g bound events)[i]? = some r' →
        (c.runs g bound events)[i]? = some r →
          r'.config.map (d.st · |>.id) = r.config.map (c.st · |>.id) ∧
          Renames.Follows (byList (c.matchedStates d)) (byList (c.matchedRows d)) r' r := by
  obtain ⟨R, hk⟩ := equivalent_renames hc h
  obtain ⟨h1, h2⟩ := R.runs hc (fun p hp => hk _ (hl p hp)) g bound events
  refine ⟨h1, fun i r' r e1 e2 => ⟨?_, h2 i r' r e1 e2⟩⟩
  rw [(h2 i r' r e1 e2).config, List.map_map]
  exact List.map_congr_left fun s _ => R.id s

/-- Two charts that are equivalent take the same steps for as long as the
configurations are legal, whatever their target lists: see
`Renames.steps`. -/
theorem equivalent_steps (hc : c.WF) (h : c.equivalent d = true) :
    (d.Legal d.firstEntry.config ↔ c.Legal c.firstEntry.config) ∧
    (c.Legal c.firstEntry.config →
      Renames.Follows (byList (c.matchedStates d)) (byList (c.matchedRows d))
        d.firstEntry c.firstEntry) ∧
    ∀ {run' run : Run},
      Renames.Follows (byList (c.matchedStates d)) (byList (c.matchedRows d)) run' run →
      c.Legal run.config → ∀ (g : Guards) (ev ev' : Option String),
        d.select g run'.config run'.history ev =
          (c.select g run.config run.history ev).map (byList (c.matchedRows d)) ∧
        (d.Legal (d.microstepCore run' ev' (d.select g run'.config run'.history ev)).config ↔
          c.Legal (c.microstepCore run ev' (c.select g run.config run.history ev)).config) ∧
        (c.Legal (c.microstepCore run ev' (c.select g run.config run.history ev)).config →
          Renames.Follows (byList (c.matchedStates d)) (byList (c.matchedRows d))
            (d.microstepCore run' ev' (d.select g run'.config run'.history ev))
            (c.microstepCore run ev' (c.select g run.config run.history ev))) :=
  have ⟨R, hk⟩ := equivalent_renames hc h
  R.steps hc hk

/-- **Two charts that are alike make the same runs**, when every configuration
a run of the first reaches is legal and what each microstep of the second
enters is apart: `equivalent_runs` for the second chart with its lists in the
order of the first, and `Relisted.runs_of_apart`, by which that order decides
nothing. -/
theorem alike_runs_of_apart (hc : c.WF) (hd : d.WF) (hl : ∀ p, c.Reaches p → c.Legal p.config)
    (hent : d.EntrySeparated) (happ : d.MeetsApart)
    (h : c.alike d = true) (g : Guards) (bound : Nat) (events : List (Guards × String)) :
    (d.runs g bound events).length = (c.runs g bound events).length ∧
      ∀ (i : Nat) (r' r : Run), (d.runs g bound events)[i]? = some r' →
        (c.runs g bound events)[i]? = some r →
          r'.config.map (d.st · |>.id) = r.config.map (c.st · |>.id) ∧
          ∃ φ τ, Renames.Follows φ τ r' r := by
  have R := d.listedBy_relisted fun s => c.states.toList.findIdx (·.id == (d.st s).id)
  obtain ⟨h1, h2⟩ := equivalent_runs hc h hl g bound events
  rw [R.runs_of_apart hd hent happ] at h1 h2
  refine ⟨h1, fun i r' r e1 e2 => ⟨?_, _, _, (h2 i r' r e1 e2).2⟩⟩
  rw [← (h2 i r' r e1 e2).1]
  exact List.map_congr_left fun s _ => (congrArg State.id (R.st s) :).symm

/-- So do two charts that are alike and `Chart.HistorySeparated`. -/
theorem alike_runs (hc : c.WF) (hd : d.WF) (hcs : c.HistorySeparated) (hds : d.HistorySeparated)
    (h : c.alike d = true) (g : Guards) (bound : Nat) (events : List (Guards × String)) :
    (d.runs g bound events).length = (c.runs g bound events).length ∧
      ∀ (i : Nat) (r' r : Run), (d.runs g bound events)[i]? = some r' →
        (c.runs g bound events)[i]? = some r →
          r'.config.map (d.st · |>.id) = r.config.map (c.st · |>.id) ∧
          ∃ φ τ, Renames.Follows φ τ r' r :=
  alike_runs_of_apart hc hd (fun _ => c.reaches_legal hc hcs) hds.entry (hds.meetsApart d hd) h
    g bound events

end matched

end Chart
end ScxmlCore
