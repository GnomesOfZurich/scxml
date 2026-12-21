import ScxmlCore.Entry

/-!
# Every configuration a run reaches is legal

`Chart.reaches_legal`: on a chart that `Chart.WF` admits and that is
`Chart.HistorySeparated`, every configuration `Chart.Reaches` records is
legal (`Chart.Legal`, section 3.11).

Without `Chart.HistorySeparated` the statement is false: `Chart.WF` checks a
target list only on its states that are not history states, and a list that
names a history state beside a state its default or record can conflict
with enters two children of one compound state (`ScxmlCore/Examples.lean`,
"Legal configurations").

The proof keeps four facts through a run: the configuration is legal, it
is in document order, the history record is good (`Chart.RecordGood`), and
the records of nested parents agree while the outer parent is not active
(`Chart.NestInv`). A microstep takes transitions free of conflict
(`Chart.select_conflictFree`) whose domains are active, so the domains are
pairwise apart. The exit removes what lies inside each domain, and the
entry, by `Chart.entry_spec`, puts back below each domain a legal
configuration with one child of it.
-/

namespace ScxmlCore

theorem ins_pairwise {x : Nat} : ∀ {l : List Nat}, l.Pairwise (· < ·) → (ins x l).Pairwise (· < ·)
  | [], _ => by simp [ins]
  | y :: l, h => by
    rw [List.pairwise_cons] at h
    unfold ins
    split
    · rename_i hxy
      exact List.pairwise_cons.2 ⟨fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hxy
        · exact Nat.lt_trans hxy (h.1 z hz), List.pairwise_cons.2 h⟩
    · split
      · exact List.pairwise_cons.2 h
      · rename_i h1 h2
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, ins_pairwise h.2⟩
        rcases mem_ins.1 hz with rfl | hz
        · simp at h2; omega
        · exact h.1 z hz

namespace Chart

variable (c : Chart)

/-! ## Exit and entry on the configuration -/

theorem foldl_ins_config {F : Run → Nat → Run}
    (hF : ∀ r s, (F r s).config = ins s r.config ∧ (F r s).history = r.history) :
    ∀ (l : List Nat) (r0 : Run),
      (∀ x, x ∈ (l.foldl F r0).config ↔ x ∈ r0.config ∨ x ∈ l) ∧
      (r0.config.Pairwise (· < ·) → (l.foldl F r0).config.Pairwise (· < ·)) ∧
      (l.foldl F r0).history = r0.history
  | [], r0 => by simp
  | s :: l, r0 => by
    obtain ⟨h1, h2, h3⟩ := foldl_ins_config hF l (F r0 s)
    rw [List.foldl_cons]
    refine ⟨fun x => ?_, fun hp => h2 ((hF r0 s).1 ▸ ins_pairwise hp), h3.trans (hF r0 s).2⟩
    rw [h1, (hF r0 s).1, mem_ins, List.mem_cons]
    grind

theorem enterStates_config (run : Run) (e : Entering) :
    (∀ x, x ∈ (c.enterStates run e).config ↔ x ∈ run.config ∨ x ∈ e.states) ∧
    (run.config.Pairwise (· < ·) → (c.enterStates run e).config.Pairwise (· < ·)) ∧
    (c.enterStates run e).history = run.history := by
  unfold enterStates
  exact foldl_ins_config (fun r s => by
    dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩) e.states _

theorem mem_foldl_erase {x : Nat} : ∀ (l cfg : List Nat), cfg.Nodup →
    ((x ∈ l.foldl List.erase cfg ↔ x ∈ cfg ∧ x ∉ l) ∧ (l.foldl List.erase cfg).Nodup)
  | [], cfg, h => by simp [h]
  | y :: l, cfg, h => by
    rw [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := mem_foldl_erase l (cfg.erase y) (h.erase y)
    refine ⟨?_, ih2⟩
    rw [ih1, h.mem_erase_iff]
    simp only [List.mem_cons]
    grind

theorem exitStates_config (run : Run) (exit : List Nat) (hn : run.config.Nodup) :
    (∀ x, x ∈ (c.exitStates run exit).config ↔ x ∈ run.config ∧ x ∉ exit) ∧
    (run.config.Pairwise (· < ·) → (c.exitStates run exit).config.Pairwise (· < ·)) ∧
    (c.exitStates run exit).history = c.recordExits run.config run.history exit.reverse := by
  unfold exitStates
  have hcfg : ∀ (l : List Nat) (run' : Run), (l.foldl (fun run s =>
      { run with queue := run.queue ++ (c.st s).onExit, config := run.config.erase s }) run').config =
        l.foldl List.erase run'.config ∧ (l.foldl (fun run s =>
      { run with queue := run.queue ++ (c.st s).onExit, config := run.config.erase s }) run').history =
        run'.history := by
    intro l
    induction l with
    | nil => intro run'; exact ⟨rfl, rfl⟩
    | cons y l ih => intro run'; exact ih _
  obtain ⟨e1, e2⟩ := hcfg exit.reverse
    { run with history := c.recordExits run.config run.history exit.reverse }
  rw [e1, e2]
  refine ⟨fun x => by rw [(mem_foldl_erase _ _ hn).1]; simp, fun hp => ?_, rfl⟩
  -- Erasing keeps the order.
  have : ∀ (l cfg : List Nat), cfg.Pairwise (· < ·) → (l.foldl List.erase cfg).Pairwise (· < ·) :=
      by
    intro l
    induction l with
    | nil => intro cfg h; exact h
    | cons y l ih => intro cfg h; exact ih _ (h.sublist (List.erase_sublist))
  exact this _ _ hp

/-! ## Domains -/

/-- Two domains that are distinct states, neither below the other. -/
def DomApart (d1 d2 : Dom) : Prop :=
  ∃ a1 a2, d1 = .state a1 ∧ d2 = .state a2 ∧ a1 ≠ a2 ∧
    c.isDescendant a1 a2 = false ∧ c.isDescendant a2 a1 = false

theorem DomApart.symm {d1 d2 : Dom} (h : c.DomApart d1 d2) : c.DomApart d2 d1 := by
  obtain ⟨a1, a2, rfl, rfl, h1, h2, h3⟩ := h
  exact ⟨a2, a1, rfl, rfl, Ne.symm h1, h3, h2⟩

theorem DomApart.disjoint {d1 d2 : Dom} (h : c.DomApart d1 d2) {x : Nat}
    (h1 : c.inside x d1 = true) (h2 : c.inside x d2 = true) : False := by
  obtain ⟨a1, a2, rfl, rfl, hne, n1, n2⟩ := h
  rcases c.under_comparable (Or.inr h1) (Or.inr h2) with (e | e) | (e | e)
  · exact hne e
  · simp [n1] at e
  · exact hne e.symm
  · simp [n2] at e

theorem domain_kind {r : Record} {t : Transition} {d : Dom} (h : c.domain r t = some d) :
    d = .root ∨ ∃ a, d = .state a ∧ c.isCompound a = true := by
  unfold domain at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · rename_i hint
      cases h
      simp only [Bool.and_eq_true] at hint
      exact Or.inr ⟨_, rfl, hint.1.2⟩
    · cases h
      simp only [findLCCA]
      split
      · rename_i a ha
        have := List.find?_some ha
        simp only [Bool.and_eq_true] at this
        exact Or.inr ⟨a, rfl, this.1⟩
      · exact Or.inl rfl

/-- The source of a selected transition is active, and the transition is in
the table. -/
theorem select_source (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {g : Guards} {r : Record}
    {ev : Option String} {i : Nat} (hi : i ∈ c.select g cfg r ev) :
    (c.tr i).source ∈ cfg ∧ i < c.tsize := by
  obtain ⟨s, hs, hf⟩ := c.mem_enabled i (c.mem_removeConflicting i hi)
  obtain ⟨a, ha, hai⟩ := c.firstEnabled_source hf
  have hal : a < c.size := by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (hcfg.states _ hs).1
    · exact Nat.lt_trans (c.lt_of_mem_ancestors ha) (hcfg.states s hs).1
  obtain ⟨hit, hsrc⟩ := c.trans_facts hwf hal hai
  refine ⟨?_, hit⟩
  rw [hsrc]
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hs
  · exact hcfg.ancestor hs ha

/-- A domain of a transition whose source is active is the root or an
active compound state, and it holds an active state. -/
theorem domain_active (hwf : c.WF) {cfg : List Nat} (hcfg : c.Legal cfg) {r : Record}
    {t : Transition} {d : Dom} (hsrc : t.source ∈ cfg) (hd : c.domain r t = some d) :
    (∀ a, d = .state a → a ∈ cfg ∧ c.isCompound a = true) ∧
      ∃ x ∈ cfg, c.inside x d = true := by
  have hst : ∀ a, d = .state a → a ∈ cfg ∧ c.isCompound a = true := by
    rintro a rfl
    refine ⟨?_, ?_⟩
    · rcases c.domain_above hd with e | e
      · exact e ▸ hsrc
      · exact hcfg.ancestor hsrc e
    · rcases c.domain_kind hd with h | ⟨b, h, hb⟩
      · cases h
      · cases h; exact hb
  refine ⟨hst, ?_⟩
  cases d with
  | root => exact ⟨t.source, hsrc, rfl⟩
  | state a =>
    obtain ⟨ha, hac⟩ := hst a rfl
    obtain ⟨y, hy, hyc, -⟩ := hcfg.compound a ha hac
    exact ⟨y, hyc, c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hy).1⟩

/-- Two transitions whose exit sets do not meet, each with an active domain,
have domains apart. -/
theorem domApart_of_conflict {cfg : List Nat} {r : Record} {i j : Nat} {d1 d2 : Dom}
    (hc : c.conflict cfg r i j = false) (ht1 : (c.tr i).targets ≠ [])
    (ht2 : (c.tr j).targets ≠ []) (hd1 : c.domain r (c.tr i) = some d1)
    (hd2 : c.domain r (c.tr j) = some d2) (hx1 : ∃ x ∈ cfg, c.inside x d1 = true)
    (hx2 : ∃ x ∈ cfg, c.inside x d2 = true) : c.DomApart d1 d2 := by
  have meet : ∀ x, x ∈ cfg → c.inside x d1 = true → c.inside x d2 = true → False := by
    intro x hx h1 h2
    rw [← Bool.not_eq_true, c.conflict_iff] at hc
    exact hc ⟨x, (c.mem_exitSet_one).2 ⟨ht1, d1, hd1, hx, h1⟩,
      (c.mem_exitSet_one).2 ⟨ht2, d2, hd2, hx, h2⟩⟩
  obtain ⟨x1, hx1, hi1⟩ := hx1
  obtain ⟨x2, hx2, hi2⟩ := hx2
  cases d1 with
  | root => exact absurd (meet x2 hx2 rfl hi2) id
  | state a1 =>
    cases d2 with
    | root => exact absurd (meet x1 hx1 hi1 rfl) id
    | state a2 =>
      refine ⟨a1, a2, rfl, rfl, fun e => ?_, Bool.eq_false_iff.2 fun h => ?_,
        Bool.eq_false_iff.2 fun h => ?_⟩
      · subst e; exact meet x1 hx1 hi1 hi1
      · exact meet x1 hx1 hi1 (c.isDescendant_trans hi1 h)
      · exact meet x2 hx2 (c.isDescendant_trans hi2 h) hi2

theorem LegalBelow.congr (hwf : c.WF) {E E' : List Nat} {d : Dom} (h : c.LegalBelow E d)
    (he : ∀ x, c.inside x d = true → (x ∈ E ↔ x ∈ E')) : c.LegalBelow E' d := by
  have child : ∀ {x y}, c.inside x d = true → y ∈ c.childStates x → c.inside y d = true :=
    fun hx hy => c.inside_trans (c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hy).1) hx
  refine ⟨fun x hx hi => h.states x ((he x hi).2 hx) hi, fun x hx hi p hp => ?_,
    fun x hx hi hc => ?_, fun x hx hi hp y hy => ?_, ?_⟩
  · rcases h.parent x ((he x hi).2 hx) hi p hp with h1 | h1
    · rcases c.parent_inside hi hp with h2 | h2
      · exact Or.inl ((he p h2).1 h1)
      · exact Or.inr h2
    · exact Or.inr h1
  · obtain ⟨y, hy, hyE, hu⟩ := h.compound x ((he x hi).2 hx) hi hc
    exact ⟨y, hy, (he y (child hi hy)).1 hyE, fun z hz hzE => hu z hz ((he z (child hi hz)).2 hzE)⟩
  · exact (he y (child hi hy)).1 (h.parallel x ((he x hi).2 hx) hi hp y hy)
  · obtain ⟨w, hw, hwi, hwd, hu⟩ := h.one
    exact ⟨w, (he w hwi).1 hw, hwi, hwd, fun y hy hyi hyd => hu y ((he y hyi).2 hy) hyi hyd⟩

/-! ## The configuration after a microstep -/

/-- A legal configuration, less what lies inside a list of active domains
apart from each other, with a legal configuration below each domain put
back, is legal. -/
theorem legal_after (hwf : c.WF) {cfg E cfg' : List Nat} {D : List Dom} (hcfg : c.Legal cfg)
    (hrel : ∀ d1 ∈ D, ∀ d2 ∈ D, d1 = d2 ∨ c.DomApart d1 d2)
    (hact : ∀ d ∈ D, ∀ a, d = .state a → a ∈ cfg ∧ c.isCompound a = true)
    (hE : ∀ x ∈ E, ∃ d ∈ D, c.inside x d = true) (hLB : ∀ d ∈ D, c.LegalBelow E d)
    (hmem : ∀ x, x ∈ cfg' ↔ (x ∈ cfg ∧ ∀ d ∈ D, c.inside x d = false) ∨ x ∈ E) :
    c.Legal cfg' := by
  have rootAll : Dom.root ∈ D → ∀ d ∈ D, d = .root := fun hr d hd => by
    rcases hrel _ hr d hd with e | ⟨a1, a2, h1, -⟩
    · exact e.symm
    · cases h1
  have kept : ∀ {x p}, (∀ d ∈ D, c.inside x d = false) → c.parent x = some p →
      ∀ d ∈ D, c.inside p d = false := fun hx hp d hd => Bool.eq_false_iff.2 fun hi => by
    have := hx d hd
    rw [c.inside_trans (c.isDescendant_of_parent hwf hp) hi] at this
    cases this
  -- A child of a state that is kept and is no domain is kept.
  have childKept : ∀ {s y}, (∀ d ∈ D, c.inside s d = false) → (∀ d ∈ D, d ≠ .state s) →
      c.parent y = some s → ∀ d ∈ D, c.inside y d = false := fun hs hns hy d hd =>
    Bool.eq_false_iff.2 fun hi => by
      cases d with
      | root => have := hs _ hd; simp [inside] at this
      | state a =>
        rcases c.parent_under hi hy with rfl | h
        · exact hns _ hd rfl
        · have := hs _ hd; simp [inside, h] at this
  refine ⟨fun x hx => ?_, fun x hx p hp => ?_, fun s hs hc => ?_, fun s hs hp => ?_, ?_⟩
  · rcases (hmem x).1 hx with ⟨hx, -⟩ | hx
    · exact hcfg.states x hx
    · obtain ⟨d, hd, hi⟩ := hE x hx
      exact (hLB d hd).states x hx hi
  · rcases (hmem x).1 hx with ⟨hx, hk⟩ | hx
    · exact (hmem p).2 (Or.inl ⟨hcfg.parent x hx p hp, kept hk hp⟩)
    · obtain ⟨d, hd, hi⟩ := hE x hx
      rcases (hLB d hd).parent x hx hi p hp with h1 | rfl
      · exact (hmem p).2 (Or.inr h1)
      · refine (hmem p).2 (Or.inl ⟨(hact _ hd p rfl).1, fun d' hd' =>
          Bool.eq_false_iff.2 fun hpi => ?_⟩)
        rcases hrel _ hd d' hd' with rfl | hap
        · simp [inside, c.not_desc_self] at hpi
        · obtain ⟨a1, a2, h1, rfl, -, n1, -⟩ := hap
          cases h1
          simp [inside, n1] at hpi
  · rcases (hmem s).1 hs with ⟨hs, hk⟩ | hs
    · by_cases hdom : ∃ d ∈ D, d = .state s
      · obtain ⟨d, hd, rfl⟩ := hdom
        obtain ⟨w, hw, hwi, hwd, hu⟩ := (hLB _ hd).one
        refine ⟨w, (c.mem_childStates_iff hwf).2 ⟨hwd, ((hLB _ hd).states w hw hwi).2⟩,
          (hmem w).2 (Or.inr hw), fun z hz hzc => ?_⟩
        have hzp := ((c.mem_childStates_iff hwf).1 hz).1
        have hzi : c.inside z (.state s) = true := c.isDescendant_of_parent hwf hzp
        rcases (hmem z).1 hzc with ⟨-, hzk⟩ | hzE
        · simp [hzk _ hd] at hzi
        · exact hu z hzE hzi hzp
      · have hns : ∀ d ∈ D, d ≠ .state s := fun d hd e => hdom ⟨d, hd, e⟩
        obtain ⟨y, hy, hyc, hu⟩ := hcfg.compound s hs hc
        have hyk := childKept hk hns ((c.mem_childStates_iff hwf).1 hy).1
        refine ⟨y, hy, (hmem y).2 (Or.inl ⟨hyc, hyk⟩), fun z hz hzc => ?_⟩
        have hzk := childKept hk hns ((c.mem_childStates_iff hwf).1 hz).1
        rcases (hmem z).1 hzc with ⟨hzc, -⟩ | hzE
        · exact hu z hz hzc
        · obtain ⟨d, hd, hi⟩ := hE z hzE
          simp [hzk d hd] at hi
    · obtain ⟨d, hd, hi⟩ := hE s hs
      obtain ⟨y, hy, hyE, hu⟩ := (hLB d hd).compound s hs hi hc
      refine ⟨y, hy, (hmem y).2 (Or.inr hyE), fun z hz hzc => ?_⟩
      have hzi : c.inside z d = true :=
        c.inside_trans (c.isDescendant_of_parent hwf ((c.mem_childStates_iff hwf).1 hz).1) hi
      rcases (hmem z).1 hzc with ⟨-, hzk⟩ | hzE
      · simp [hzk d hd] at hzi
      · exact hu z hz hzE
  · rcases (hmem s).1 hs with ⟨hs, hk⟩ | hs
    · have hns : ∀ d ∈ D, d ≠ .state s := fun d hd e => by
        have := (hact d hd s e).2
        rcases c.kind_cases s with ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩ |
          ⟨-, -, -, h1⟩ <;>
          simp_all
      intro y hy
      exact (hmem y).2 (Or.inl ⟨hcfg.parallel s hs hp y hy,
        childKept hk hns ((c.mem_childStates_iff hwf).1 hy).1⟩)
    · obtain ⟨d, hd, hi⟩ := hE s hs
      intro y hy
      exact (hmem y).2 (Or.inr ((hLB d hd).parallel s hs hi hp y hy))
  · by_cases hroot : Dom.root ∈ D
    · obtain ⟨w, hw, -, hwd, hu⟩ := (hLB _ hroot).one
      refine ⟨w, c.mem_topLevel_iff.2 ⟨((hLB _ hroot).states w hw rfl).1, hwd⟩,
        (hmem w).2 (Or.inr hw), fun y hy hyc => ?_⟩
      rcases (hmem y).1 hyc with ⟨-, hyk⟩ | hyE
      · simp [inside] at hyk; exact absurd (hyk _ hroot) (by simp)
      · exact hu y hyE rfl (c.mem_topLevel_iff.1 hy).2
    · have topKept : ∀ {y}, c.parent y = none → ∀ d ∈ D, c.inside y d = false :=
        fun hy d hd => by
        cases d with
        | root => exact absurd hd hroot
        | state a => exact c.not_desc_of_top hy
      obtain ⟨w, hw, hwc, hu⟩ := hcfg.root
      refine ⟨w, hw, (hmem w).2 (Or.inl ⟨hwc, topKept (c.mem_topLevel_iff.1 hw).2⟩),
        fun y hy hyc => ?_⟩
      rcases (hmem y).1 hyc with ⟨hyc, -⟩ | hyE
      · exact hu y hy hyc
      · obtain ⟨d, hd, hi⟩ := hE y hyE
        simp [topKept (c.mem_topLevel_iff.1 hy).2 d hd] at hi

theorem legal_of_below_root {E cfg : List Nat} (h : c.LegalBelow E .root)
    (hmem : ∀ x, x ∈ cfg ↔ x ∈ E) : c.Legal cfg := by
  refine ⟨fun x hx => h.states x ((hmem x).1 hx) rfl, fun x hx p hp => ?_,
    fun s hs hc => ?_, fun s hs hp y hy =>
        (hmem y).2 (h.parallel s ((hmem s).1 hs) rfl hp y hy), ?_⟩
  · rcases h.parent x ((hmem x).1 hx) rfl p hp with h1 | h1
    · exact (hmem p).2 h1
    · cases h1
  · obtain ⟨y, hy, hyE, hu⟩ := h.compound s ((hmem s).1 hs) rfl hc
    exact ⟨y, hy, (hmem y).2 hyE, fun z hz hzc => hu z hz ((hmem z).1 hzc)⟩
  · obtain ⟨w, hw, -, hwd, hu⟩ := h.one
    exact ⟨w, c.mem_topLevel_iff.2 ⟨(h.states w hw rfl).1, hwd⟩, (hmem w).2 hw,
      fun y hy hyc => hu y ((hmem y).1 hyc) rfl (c.mem_topLevel_iff.1 hy).2⟩

theorem entryFuel_ge (d : Dom) : 2 * (c.size - bnd d) + 2 ≤ c.entryFuel := by
  have : c.size + 1 ≤ (c.size + 1) * (c.size + 1) := Nat.le_mul_of_pos_left _ (by omega)
  unfold entryFuel
  rw [Nat.mul_assoc]
  omega

/-- The entry of transitions with domains apart, each with good targets whose
effective targets lie inside its domain, puts below each domain a legal
configuration and nothing outside the domains. -/
theorem entrySet_spec (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record}
    (hr : c.RecordGood r) (doms : List (Transition × Dom))
    (hpw : doms.Pairwise (fun a b => c.DomApart a.2 b.2))
    (hnb : ∀ td ∈ doms, c.NestBelow r td.2)
    (hd : ∀ td ∈ doms, (∀ x ∈ td.1.targets, x < c.size) ∧ c.GoodListR r td.1.targets ∧
      td.1.targets ≠ [] ∧ (td.2 = .root ∨ ∃ a, td.2 = .state a ∧ c.isCompound a = true) ∧
      ∀ y ∈ c.effTargets r td.1.targets, c.inside y td.2 = true) :
    (∀ x ∈ (c.entrySet r doms).states, ∃ td ∈ doms, c.inside x td.2 = true) ∧
    ∀ td ∈ doms, c.LegalBelow (c.entrySet r doms).states td.2 := by
  unfold entrySet
  refine foldl_pre (fun pre (e : Entering) =>
      (∀ x ∈ e.states, ∃ td ∈ pre, c.inside x td.2 = true) ∧
      ∀ td ∈ pre, c.LegalBelow e.states td.2) doms [] {} ⟨by simp, by simp⟩ ?_
  intro pre td rest e hs ⟨h1, h2⟩
  obtain ⟨t, d⟩ := td
  simp only [List.nil_append] at hs
  have htd : (t, d) ∈ doms := by rw [hs]; simp
  have hbefore : ∀ td' ∈ pre, c.DomApart td'.2 d := by
    have := hpw
    rw [hs, List.pairwise_append] at this
    exact fun td' h' => this.2.2 td' h' (t, d) (by simp)
  obtain ⟨hlt, hgood, hne, hkind, hin⟩ := hd _ htd
  have hcall := Call.top c hwf hlt
  have ctx : c.ListCtx d (c.effTargets r t.targets)
      ({ e with historyContent := union e.historyContent (c.effDefaults r t.targets) } :
        Entering).states := by
    refine ⟨?_, c.effTargetsAux_nodup r _ _ _, c.eff_ne_nil hwf hsep hr hcall hne,
      c.eff_compat hwf hsep hr _ _ _ hcall hgood, fun y hy => ?_, fun x hx => ?_⟩
    · rcases hkind with rfl | ⟨a, rfl, ha⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl, ha⟩
    · obtain ⟨y1, y2, -⟩ := (c.eff_facts hwf hsep hr _ _ _ hcall).1 y hy
      exact ⟨y1, y2, hin y hy⟩
    · obtain ⟨td', h', hi⟩ := h1 x hx
      exact Bool.eq_false_iff.2 fun hi' => (hbefore td' h').disjoint c hi hi'
  obtain ⟨k, w, lb⟩ := (c.entry_spec hwf hsep hr d (hnb _ htd) c.entryFuel).2 d _ _ ctx (Or.inl rfl)
    (c.entryFuel_ge d)
  refine ⟨fun x hx => ?_, fun td' h' => ?_⟩
  · rcases w x hx with hx | hx
    · obtain ⟨td', h'', hi⟩ := h1 x hx
      exact ⟨td', by simp [h''], hi⟩
    · exact ⟨(t, d), by simp, hx⟩
  · rcases List.mem_append.1 h' with h' | h'
    · refine (h2 td' h').congr c hwf fun x hi => ⟨k x, fun hx => ?_⟩
      rcases w x hx with hx | hx
      · exact hx
      · exact absurd ((hbefore td' h').disjoint c hi hx) id
    · rw [List.mem_singleton.1 h']
      exact lb

theorem microstepCore_facts (run : Run) (ev : Option String) (ts : List Nat) :
    (c.microstepCore run ev ts).history =
      (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).history ∧
    (∀ x, x ∈ (c.microstepCore run ev ts).config ↔
      x ∈ (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).config ∨
      x ∈ (c.entrySet (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).history
        ((ts.map c.tr).filterMap (fun t =>
          if t.targets.isEmpty then none else (c.domain run.history t).map (t, ·)))).states) ∧
    ((c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).config.Pairwise (· < ·) →
      (c.microstepCore run ev ts).config.Pairwise (· < ·)) := by
  unfold microstepCore
  obtain ⟨h1, h2, h3⟩ := c.enterStates_config
    { c.exitStates run (c.exitSet run.config run.history (ts.map c.tr)) with
      queue := c.executeTransitionContent
        (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).queue ts }
    (c.entrySet (c.exitStates run (c.exitSet run.config run.history (ts.map c.tr))).history
      ((ts.map c.tr).filterMap (fun t =>
        if t.targets.isEmpty then none else (c.domain run.history t).map (t, ·))))
  exact ⟨h3, h1, h2⟩

theorem pairwise_mem' {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact Or.inl (h.1 b h2)
    · subst h2; exact Or.inr (h.1 a h1)
    · exact pairwise_mem' h.2 h1 h2 hne

/-- A history state of a transition's targets whose parent does not hold
the source has its parent inside the transition's domain. -/
theorem parent_inside_domain (hwf : c.WF) (hsep : c.HistorySeparated) {r : Record}
    (hr : c.RecordGood r) {t : Transition} {d : Dom} (hd : c.domain r t = some d)
    (hlt : ∀ x ∈ t.targets, x < c.size) {a p : Nat} (ha : a ∈ t.targets)
    (hah : c.isHistory a = true) (hp : c.parent a = some p)
    (hout : c.outside t.source a = true) : c.inside p d = true := by
  obtain ⟨y, hy, ho⟩ := (c.eff_facts hwf hsep hr _ _ _ (Call.top c hwf hlt)).2 a ha
  rcases ho with ⟨hnh, -⟩ | ⟨-, q, hq, hyq⟩
  · simp [hah] at hnh
  rw [hp] at hq
  cases hq
  have hyd := c.effTargets_inside_domain hd y hy
  simp only [outside, hp, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hout
  have bad : ¬c.Under t.source p := by
    rintro (e | e)
    · exact hout.1 e
    · simp [hout.2] at e
  cases d with
  | root => rfl
  | state a' =>
    have hsrc : c.Under t.source a' := by
      rcases c.domain_above hd with e | e
      · rw [e]
        exact Under.refl c _
      · exact Or.inr (c.isDescendant_iff.2 e)
    rcases c.under_comparable (x := y) (Or.inr hyq) (Or.inr hyd) with (e | e) | (e | e)
    · subst e
      exact absurd hsrc bad
    · exact e
    · subst e
      exact absurd hsrc bad
    · exact absurd (Under.trans c hsrc (Or.inr e)) bad

/-- The pairs of a transition's targets, when the records of nested parents
whose outer parent lies inside its domain agree. -/
theorem rowPair_good (hwf : c.WF) (hsep : c.HistorySeparated) {r r1 : Record}
    (hr : c.RecordGood r) {t : Transition} {d : Dom} (hd : c.domain r t = some d)
    (hlt : ∀ x ∈ t.targets, x < c.size) (hnb : c.NestBelow r1 d) :
    ∀ a ∈ t.targets, ∀ b ∈ t.targets, c.rowPair t.source a b = true →
      c.separatedPair a b = true ∨ (c.nestPair a b = true ∧ c.Agree r1 a b) ∨
        (c.nestPair b a = true ∧ c.Agree r1 b a) := by
  intro a ha b hb h
  simp only [rowPair, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨h, ho⟩) | ⟨h, ho⟩
  · exact Or.inl h
  · obtain ⟨p, q, hn⟩ := c.nestPair_nested h
    exact Or.inr (Or.inl ⟨h, hnb a b p q hn
      (c.parent_inside_domain hwf hsep hr hd hlt ha hn.1 hn.2.2.1 ho)⟩)
  · obtain ⟨p, q, hn⟩ := c.nestPair_nested h
    exact Or.inr (Or.inr ⟨h, hnb b a p q hn
      (c.parent_inside_domain hwf hsep hr hd hlt hb hn.1 hn.2.2.1 ho)⟩)

/-- **A microstep keeps the configuration legal**, in document order, the
record good and the records of nested parents agreeing. -/
theorem microstep_legal (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair}
    (hcfg : c.Legal p.config) (hsort : p.config.Pairwise (· < ·)) (hr : c.RecordGood p.history)
    (hinv : c.NestInv p.config p.history) (g : Guards) (ev : Option String) :
    c.Legal (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).config ∧
    (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).config.Pairwise (· < ·) ∧
    c.RecordGood (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).history ∧
    c.NestInv (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).config
      (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).history :=
        by
  simp only [Run.ofPair]
  obtain ⟨m1, m2, m3⟩ := c.microstepCore_facts { config := p.config, history := p.history } ev
    (c.select g p.config p.history ev)
  generalize hts : c.select g p.config p.history ev = ts at m1 m2 m3 ⊢
  have hnd : p.config.Nodup := hsort.imp Nat.ne_of_lt
  obtain ⟨x1, x2, x3⟩ := c.exitStates_config { config := p.config, history := p.history }
    (c.exitSet p.config p.history (ts.map c.tr)) hnd
  rw [x3] at m1 m2
  -- The exit set and the domains.
  generalize hdoms : (ts.map c.tr).filterMap (fun t =>
    if t.targets.isEmpty then none else (c.domain p.history t).map (t, ·)) = doms at m2
  have mem_doms : ∀ t d, (t, d) ∈ doms ↔
      ∃ i ∈ ts, t = c.tr i ∧ t.targets ≠ [] ∧ c.domain p.history t = some d := by
    intro t d
    rw [← hdoms, List.mem_filterMap]
    constructor
    · rintro ⟨t', ht', hf⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht'
      split at hf
      · simp at hf
      · rename_i hne
        obtain ⟨d', hd', he⟩ := Option.map_eq_some_iff.1 hf
        cases he
        exact ⟨i, hi, rfl, by simpa using hne, hd'⟩
    · rintro ⟨i, hi, rfl, hne, hd⟩
      refine ⟨c.tr i, List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
      simp [List.isEmpty_iff, hne, hd]
  have mem_exit : ∀ x, x ∈ c.exitSet p.config p.history (ts.map c.tr) ↔
      x ∈ p.config ∧ ∃ td ∈ doms, c.inside x td.2 = true := by
    intro x
    rw [c.mem_exitSet]
    constructor
    · rintro ⟨t, ht, hne, d, hd, hx, hi⟩
      obtain ⟨i, hi', rfl⟩ := List.mem_map.1 ht
      exact ⟨hx, (c.tr i, d), (mem_doms _ _).2 ⟨i, hi', rfl, hne, hd⟩, hi⟩
    · rintro ⟨hx, ⟨t, d⟩, htd, hi⟩
      obtain ⟨i, hi', rfl, hne, hd⟩ := (mem_doms _ _).1 htd
      exact ⟨c.tr i, List.mem_map.2 ⟨i, hi', rfl⟩, hne, d, hd, hx, hi⟩
  have hsel : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize := fun i hi =>
    c.select_source hwf hcfg (hts ▸ hi)
  -- Facts about each domain.
  have domFacts : ∀ t d, (t, d) ∈ doms → ∃ i ∈ ts, t = c.tr i ∧ t.targets ≠ [] ∧
      c.domain p.history t = some d ∧
      (∀ a, d = .state a → a ∈ p.config ∧ c.isCompound a = true) ∧
      ∃ x ∈ p.config, c.inside x d = true := by
    intro t d htd
    obtain ⟨i, hi, rfl, hne, hd⟩ := (mem_doms _ _).1 htd
    obtain ⟨ha, hx⟩ := c.domain_active hwf hcfg (hsel i hi).1 hd
    exact ⟨i, hi, rfl, hne, hd, ha, hx⟩
  -- The domains are apart.
  have hpw : doms.Pairwise (fun a b => c.DomApart a.2 b.2) := by
    rw [← hdoms, List.filterMap_map]
    have hcf := hts ▸ c.select_conflictFree g p.config p.history ev
    refine List.Pairwise.filterMap _ (fun i j hij b hb b' hb' => ?_)
      (hcf.imp_of_mem fun {i j} hi hj h => (⟨h, hi, hj⟩ : _ ∧ i ∈ ts ∧ j ∈ ts))
    obtain ⟨hc, hi, hj⟩ := hij
    simp only [Function.comp] at hb hb'
    split at hb
    · simp at hb
    · split at hb'
      · simp at hb'
      · rename_i hne1 hne2
        obtain ⟨d1, hd1, rfl⟩ := Option.map_eq_some_iff.1 hb
        obtain ⟨d2, hd2, rfl⟩ := Option.map_eq_some_iff.1 hb'
        obtain ⟨-, -, -, -, -, -, hx1⟩ := domFacts _ _ ((mem_doms _ _).2
          ⟨i, hi, rfl, by simpa using hne1, hd1⟩)
        obtain ⟨-, -, -, -, -, -, hx2⟩ := domFacts _ _ ((mem_doms _ _).2
          ⟨j, hj, rfl, by simpa using hne2, hd2⟩)
        exact c.domApart_of_conflict hc (by simpa using hne1) (by simpa using hne2) hd1 hd2 hx1 hx2
  have hrel : ∀ td1 ∈ doms, ∀ td2 ∈ doms, td1.2 = td2.2 ∨ c.DomApart td1.2 td2.2 := by
    intro td1 h1 td2 h2
    by_cases e : td1 = td2
    · exact Or.inl (e ▸ rfl)
    · rcases pairwise_mem' hpw h1 h2 e with h | h
      · exact Or.inr h
      · exact Or.inr (h.symm c)
  -- The record after the exits.
  have hr1 : c.RecordGood (c.recordExits p.config p.history
      (c.exitSet p.config p.history (ts.map c.tr)).reverse) :=
    c.recordExits_good hwf hcfg hr fun s hs => ((mem_exit s).1 (List.mem_reverse.1 hs)).1
  -- The records of nested parents after the exits.
  have hinv1 : c.NestInv (c.exitStates { config := p.config, history := p.history }
      (c.exitSet p.config p.history (ts.map c.tr))).config
      (c.recordExits p.config p.history (c.exitSet p.config p.history (ts.map c.tr)).reverse) :=
    c.nestInv_exits hwf hcfg hinv (fun s hs => ((mem_exit s).1 (List.mem_reverse.1 hs)).1)
      (fun s hs x hx hxs => by
        obtain ⟨-, td, htd, hi⟩ := (mem_exit s).1 (List.mem_reverse.1 hs)
        exact List.mem_reverse.2 ((mem_exit x).2 ⟨hx, td, htd, c.inside_trans hxs hi⟩))
      (fun x => by simp only [x1, List.mem_reverse])
  have hnb : ∀ td ∈ doms, c.NestBelow (c.recordExits p.config p.history
      (c.exitSet p.config p.history (ts.map c.tr)).reverse) td.2 := by
    intro td htd a b q1 q2 hn hin
    refine hinv1 a b q1 q2 hn fun hq => ?_
    have hq' := (x1 q1).1 hq
    exact hq'.2 ((mem_exit q1).2 ⟨hq'.1, td, htd, hin⟩)
  have changed : ∀ h q, c.isHistory h = true → c.parent h = some q →
      (c.recordExits p.config p.history
        (c.exitSet p.config p.history (ts.map c.tr)).reverse).restores h ≠
        p.history.restores h → q ∈ c.exitSet p.config p.history (ts.map c.tr) := by
    intro h q hh hq hne
    rw [restores_eq, restores_eq, c.recordExits_get? hwf] at hne
    by_cases hc : c.isHistory h = true ∧ ∃ p', c.parent h = some p' ∧
        p' ∈ (c.exitSet p.config p.history (ts.map c.tr)).reverse
    · obtain ⟨-, p', hp', hm⟩ := hc
      rw [hq] at hp'
      cases hp'
      exact List.mem_reverse.1 hm
    · simp only [hc, ite_false] at hne
      exact absurd rfl hne
  -- The entry.
  obtain ⟨e1, e2⟩ := c.entrySet_spec hwf hsep hr1 doms hpw hnb fun ⟨t, d⟩ htd => by
    obtain ⟨i, hi, rfl, hne, hd, -, -⟩ := domFacts t d htd
    have hit := (hsel i hi).2
    have htl : c.targetList (c.tr i).targets = true := by
      have := hwf.2.2 i hit
      simp only [transitionOk, Bool.and_eq_true] at this
      exact this.2
    refine ⟨fun x hx => c.targetList_lt htl hx,
      c.goodListR_of htl (c.rowPair (c.tr i).source)
        (c.rowPair_good hwf hsep hr hd (fun x hx => c.targetList_lt htl hx) (hnb _ htd))
        (hsep.2.2 i hit), hne,
      c.domain_kind hd, ?_⟩
    refine c.eff_change hwf hsep hr hr1 (fun y => c.inside y d = true) ?_ _ _ _
      (Call.top c hwf fun x hx => c.targetList_lt htl hx) (c.effTargets_inside_domain hd)
    intro h q hh hq hne ⟨y0, hy0q, hy0d⟩ y hyq
    obtain ⟨-, ⟨t', d'⟩, htd', hqi⟩ := (mem_exit q).1 (changed h q hh hq hne)
    cases d with
    | root => rfl
    | state a =>
      have rel := hrel (c.tr i, .state a) htd (t', d') htd'
      have bad : c.isDescendant a a = true ∨ c.inside a d' = true → False := by
        rintro (h' | h')
        · simp [c.not_desc_self] at h'
        · rcases rel with e | ⟨a1, a2, h1, h2, -, n1, -⟩
          · simp only at e
            subst e
            simp [inside, c.not_desc_self] at h'
          · simp only at h1 h2
            cases h1
            subst h2
            simp [inside, n1] at h'
      rcases c.under_comparable (x := y0) (Or.inr hy0q) (Or.inr hy0d) with (e | e) | (e | e)
      · subst e; exact absurd (Or.inr hqi) bad
      · exact c.isDescendant_trans hyq e
      · subst e; exact absurd (Or.inr hqi) bad
      · exact absurd (Or.inr (c.inside_trans e hqi)) bad
  -- Assemble.
  refine ⟨c.legal_after hwf hcfg (D := doms.map Prod.snd)
    (E := (c.entrySet (c.recordExits p.config p.history
      (c.exitSet p.config p.history (ts.map c.tr)).reverse) doms).states) ?_ ?_ ?_ ?_ fun x => ?_,
    m3 (x2 hsort), m1 ▸ hr1, ?_⟩
  · intro d1 h1 d2 h2
    obtain ⟨td1, h1', rfl⟩ := List.mem_map.1 h1
    obtain ⟨td2, h2', rfl⟩ := List.mem_map.1 h2
    exact hrel td1 h1' td2 h2'
  · intro d hd a ha
    obtain ⟨⟨t, d'⟩, htd, rfl⟩ := List.mem_map.1 hd
    obtain ⟨-, -, -, -, -, hact, -⟩ := domFacts t d' htd
    exact hact a ha
  · intro x hx
    obtain ⟨td, htd, hi⟩ := e1 x hx
    exact ⟨td.2, List.mem_map.2 ⟨td, htd, rfl⟩, hi⟩
  · intro d hd
    obtain ⟨td, htd, rfl⟩ := List.mem_map.1 hd
    exact e2 td htd
  · rw [m2, x1, mem_exit]
    constructor
    · rintro (⟨hx, hn⟩ | hx)
      · refine Or.inl ⟨hx, fun d hd => Bool.eq_false_iff.2 fun hi => hn ⟨hx, ?_⟩⟩
        obtain ⟨td, htd, rfl⟩ := List.mem_map.1 hd
        exact ⟨td, htd, hi⟩
      · exact Or.inr hx
    · rintro (⟨hx, hk⟩ | hx)
      · refine Or.inl ⟨hx, fun ⟨_, td, htd, hi⟩ => ?_⟩
        simp [hk td.2 (List.mem_map.2 ⟨td, htd, rfl⟩)] at hi
      · exact Or.inr hx
  · rw [m1]
    exact hinv1.mono fun x hx => (m2 x).2 (Or.inl hx)

/-- The four facts a run keeps: the configuration is legal and in document
order, the history record is good, and the records of nested parents agree
while the outer parent is not active. -/
theorem reaches_good (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (h : c.Reaches p) :
    c.Legal p.config ∧ p.config.Pairwise (· < ·) ∧ c.RecordGood p.history ∧
      c.NestInv p.config p.history := by
  induction h with
  | first =>
    have hchart := hwf.1
    simp only [chartOk, Bool.and_eq_true, decide_eq_true_eq] at hchart
    have hne : c.initial ≠ [] := by simpa using hchart.1.1.1.2
    obtain ⟨e1, e2⟩ := c.entrySet_spec hwf hsep (c.recordGood_nil)
      [({ source := 0, targets := c.initial }, .root)] (List.pairwise_singleton _ _)
      (fun td _ => c.nestBelow_nil td.2)
      fun td htd => by
        rw [List.mem_singleton.1 htd]
        exact ⟨fun x hx => c.initial_lt hwf hx,
          c.goodListR_of hchart.1.1.2 c.initialPair
            (c.initialPair_good (c.nestBelow_nil .root) fun _ _ _ _ => rfl) hsep.1, hne,
          Or.inl rfl, fun _ _ => rfl⟩
    obtain ⟨f1, f2, f3⟩ := c.enterStates_config { config := [], history := [] }
      (c.entrySet [] [({ source := 0, targets := c.initial }, .root)])
    refine ⟨c.legal_of_below_root (e2 ({ source := 0, targets := c.initial }, .root) (by simp))
      fun x => ?_, f2 List.Pairwise.nil, ?_, ?_⟩
    · rw [Run.pair, firstEntry]
      dsimp only
      rw [f1]
      simp
    · show c.RecordGood c.firstEntry.history
      rw [firstEntry]
      dsimp only
      rw [f3]
      exact c.recordGood_nil
    · show c.NestInv c.firstEntry.config c.firstEntry.history
      rw [firstEntry]
      dsimp only
      rw [f3]
      exact c.nestInv_nil _
  | micro g ev _ _ _ ih =>
    exact c.microstep_legal hwf hsep ih.1 ih.2.1 ih.2.2.1 ih.2.2.2 g ev

/-- **Every configuration a run reaches is legal.** On a chart that
`Chart.WF` admits and that is `Chart.HistorySeparated`, every configuration
`Chart.Reaches` records, microstep by microstep for any events and any
guards, is a legal state configuration in the sense of section 3.11. -/
theorem reaches_legal (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (h : c.Reaches p) :
    c.Legal p.config :=
  (c.reaches_good hwf hsep h).1

end Chart
end ScxmlCore
