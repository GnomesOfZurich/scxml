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
the records of siblings, and of nested parents while the outer one is not
active, agree (`Chart.NestInv`). A microstep takes transitions free of conflict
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

/-- A transition with a target has a domain. -/
theorem domain_isSome (hwf : c.WF) {r : Record} {t : Transition} (hl : ∀ x ∈ t.targets, x < c.size)
    (hne : t.targets ≠ []) : ∃ d, c.domain r t = some d := by
  have : c.effTargets r t.targets ≠ [] := c.eff_ne_nil hwf (Call.top c hwf hl) hne
  unfold domain
  rw [ite_eq_right (by simpa [List.isEmpty_iff] using this)]
  split <;> exact ⟨_, rfl⟩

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
        rw [c.not_parallel_of_compound (hact d hd s e).2] at hp
        cases hp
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

/-- The entry of transitions with domains apart, each with effective
targets that are apart and lie inside its domain, puts below each domain a legal
configuration and nothing outside the domains. -/
theorem entrySet_spec (hwf : c.WF) (hent : c.EntrySeparated) {r : Record}
    (hr : c.RecordGood r) (doms : List (Transition × Dom))
    (hpw : doms.Pairwise (fun a b => c.DomApart a.2 b.2))
    (hnb : ∀ td ∈ doms, c.NestBelow r td.2)
    (hd : ∀ td ∈ doms, (∀ x ∈ td.1.targets, x < c.size) ∧
      c.Compatible (c.effTargets r td.1.targets) ∧ td.1.targets ≠ [] ∧
      (td.2 = .root ∨ ∃ a, td.2 = .state a ∧ c.isCompound a = true) ∧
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
    refine ⟨?_, c.effTargetsAux_nodup r _ _ _, c.eff_ne_nil hwf hcall hne, hgood,
      fun y hy => ?_, fun x hx => ?_⟩
    · rcases hkind with rfl | ⟨a, rfl, ha⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl, ha⟩
    · obtain ⟨y1, y2, -⟩ := (c.eff_facts hwf hr _ _ _ hcall).1 y hy
      exact ⟨y1, y2, hin y hy⟩
    · obtain ⟨td', h', hi⟩ := h1 x hx
      exact Bool.eq_false_iff.2 fun hi' => (hbefore td' h').disjoint c hi hi'
  obtain ⟨k, w, lb⟩ := (c.entry_spec hwf hent hr d (hnb _ htd) c.entryFuel).2 d _ _ ctx (Or.inl rfl)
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

/-- Where what a history state of `q` stands for lies below a state `z` below
`q`, a record or the default of the history state fits there. -/
theorem fits_of_inside (hwf : c.WF) {r : Record} (hr : c.RecordGood r) {x q z : Nat}
    (hh : c.isHistory x = true) (hq : c.parent x = some q) (hzq : c.isDescendant z q = true)
    (hin : ∀ y, c.Eff r x y → c.isDescendant y z = true) :
    (c.recordFits q x z || c.defaultFits x z) = true := by
  rw [Bool.or_eq_true]
  cases hv : r.restores x with
  | none =>
    refine Or.inr (List.all_eq_true.2 fun y hy => ?_)
    cases hyh : c.isHistory y
    · simp [hin y (.default hh hv hy (.state hyh))]
    · simp
  | some v =>
    left
    obtain ⟨cfg, q', hcfg, hq', hqc, rfl⟩ := hr.fromCfg x v hv
    rw [hq] at hq'
    cases hq'
    have hin' : ∀ y ∈ c.recordOf cfg q x, c.isDescendant y z = true := fun y hy =>
      hin y (.held hh hv hy)
    have hk : c.kind x = .history .deep := by
      -- A child of `q` does not lie below `z`.
      refine Classical.byContradiction fun hk => ?_
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (c.recordOf_ne_nil hwf hcfg hqc hq)
      have hyz := hin' y hy
      have hyq := ((c.mem_recordOf_iff).1 hy).2
      simp only [hk, ite_false] at hyq
      obtain ⟨p', hp', -, hu⟩ := c.isDescendant_iff_parent.1 hyz
      rw [hyq] at hp'
      cases hp'
      have := hu.le
      have := c.lt_of_isDescendant hzq
      omega
    simp only [recordFits, hk, beq_self_eq_true, Bool.true_and, List.all_eq_true]
    intro b _
    by_cases hbh : c.isHistory b = true
    · simp [hbh]
    rw [Bool.not_eq_true] at hbh
    cases hf : c.forced q b
    · simp
    -- An atomic state at or below `b` is recorded, so it lies below `z`.
    obtain ⟨hbc, hbq⟩ := c.forced_mem hwf hcfg hqc hbh hf
    obtain ⟨y, hyc, hya, hyb⟩ : ∃ y ∈ cfg, c.isAtomic y = true ∧ c.Under y b := by
      cases hba : c.isAtomic b
      · obtain ⟨y, h1, h2, h3⟩ := c.exists_atomic_below hwf hcfg b hbc hba
        exact ⟨y, h1, h2, Or.inr h3⟩
      · exact ⟨b, hbc, hba, Or.inl rfl⟩
    have hyz := hin' y ((c.mem_recordOf_iff).2
      ⟨hyc, by simp [hk, hya, c.desc_of_under_desc hyb hbq]⟩)
    rcases c.under_comparable hyb (Or.inr hyz) with (e | e) | (e | e) <;> simp [e]

/-- The parent of a history state that a transition `leaves` lies inside the
transition's domain. -/
theorem parent_inside_domain (hwf : c.WF) {r : Record}
    (hr : c.RecordGood r) {t : Transition} {d : Dom} (hd : c.domain r t = some d)
    (hlt : ∀ x ∈ t.targets, x < c.size) {a : Nat} (ha : a ∈ t.targets)
    (hout : c.leaves t a = true) {p : Nat} (hp : c.parent a = some p) :
    c.inside p d = true := by
  cases d with
  | root => rfl
  | state z =>
    have hin := c.effTargets_inside_domain hd
    -- Some state below the domain is the target or lies below its parent.
    have meets : ∀ x ∈ t.targets, ∃ y, c.isDescendant y z = true ∧ c.Origin x y := fun x hx => by
      obtain ⟨y, hy, ho⟩ := (c.eff_facts hwf hr _ _ _ (Call.top c hwf hlt)).2 x hx
      exact ⟨y, hin y hy, ho⟩
    have hhold : c.mayHold t z = true := by
      refine List.all_eq_true.2 fun x hx => ?_
      obtain ⟨y, hy, ho⟩ := meets x hx
      rcases ho with ⟨hh, rfl⟩ | ⟨hh, q, hq, hyq⟩
      · simp [hh, hy]
      · simp only [hh, ite_true, anchor, hq, Option.getD_some, Bool.or_eq_true, beq_iff_eq,
          Bool.and_eq_true]
        rcases c.under_comparable (Or.inr hyq) (Or.inr hy) with (e | e) | (e | e)
        · exact Or.inl (Or.inl e)
        · exact Or.inl (Or.inr e)
        · exact Or.inl (Or.inl e.symm)
        · refine Or.inr ⟨e, ?_⟩
          have := c.fits_of_inside hwf hr hh hq e fun w hw =>
            hin w ((c.mem_effTargets_iff hwf hlt).2 ⟨x, hx, hw⟩)
          simpa using this
    have hno : z = p ∨ c.isDescendant z p = true → False := fun e => by
      simp only [leaves, hp, List.all_eq_true] at hout
      have hzc : c.isCompound z = true := by
        rcases c.domain_kind hd with e | ⟨z', e, hc⟩
        · cases e
        · cases e
          exact hc
      have := hout z (by
        rcases c.domain_from hd with ⟨rfl, hi⟩ | hz
        · simp [hi]
        · split
          · exact List.mem_cons_of_mem _ hz
          · exact hz)
      rcases e with rfl | e <;> simp_all
    obtain ⟨y, hy, ho⟩ := meets a ha
    have hyp : c.isDescendant y p = true := by
      rcases ho with ⟨-, rfl⟩ | ⟨-, q, hq, hyq⟩
      · exact c.isDescendant_of_parent hwf hp
      · rw [hp] at hq
        cases hq
        exact hyq
    rcases c.under_comparable (Or.inr hyp) (Or.inr hy) with (e | e) | (e | e)
    · exact (hno (Or.inl e.symm)).elim
    · exact e
    · exact (hno (Or.inl e)).elim
    · exact (hno (Or.inr e)).elim

/-- **The effective targets stay inside the domain** when the record changes
only for history states whose parent lies inside the domain itself or one
apart from it. -/
theorem eff_stays (hwf : c.WF) {r r1 : Record} (hr : c.RecordGood r) (hr1 : c.RecordGood r1)
    {t : Transition} {d : Dom} (hd : c.domain r t = some d) (hlt : ∀ x ∈ t.targets, x < c.size)
    (hch : ∀ h q, c.isHistory h = true → c.parent h = some q → r1.restores h ≠ r.restores h →
      ∃ d', c.inside q d' = true ∧ (d = d' ∨ c.DomApart d d')) :
    ∀ y ∈ c.effTargets r1 t.targets, c.inside y d = true := by
  refine c.eff_change hwf hr hr1 (fun y => c.inside y d = true) ?_ (Call.top c hwf hlt)
    (c.effTargets_inside_domain hd)
  intro h q hh hq hne ⟨y0, hy0q, hy0d⟩ y hyq
  obtain ⟨d', hqi, rel⟩ := hch h q hh hq hne
  cases d with
  | root => rfl
  | state a =>
    have bad : c.isDescendant a a = true ∨ c.inside a d' = true → False := by
      rintro (h' | h')
      · simp [c.not_desc_self] at h'
      · rcases rel with e | ⟨a1, a2, h1, h2, -, n1, -⟩
        · subst e
          simp [inside, c.not_desc_self] at h'
        · cases h1
          subst h2
          simp [inside, n1] at h'
    rcases c.under_comparable (x := y0) (Or.inr hy0q) (Or.inr hy0d) with (e | e) | (e | e)
    · subst e; exact absurd (Or.inr hqi) bad
    · exact c.isDescendant_trans hyq e
    · subst e; exact absurd (Or.inr hqi) bad
    · exact absurd (Or.inr (c.inside_trans e hqi)) bad

/-- The record after the exits of a microstep of the transitions `ts`. -/
def afterExits (p : Pair) (ts : List Nat) : Record :=
  c.recordExits p.config p.history (c.exitSet p.config p.history (ts.map c.tr)).reverse

/-- What each transition of `ts` enters, by the record the exits of `ts` from
`p` leave, is apart: what the entry needs to end in a legal configuration,
whatever the order of the targets. -/
def RowsApart (p : Pair) (ts : List Nat) : Prop :=
  ∀ i ∈ ts, c.Compatible (c.effTargets (c.afterExits p ts) (c.tr i).targets)

/-- Rows that are apart have no target below another one. -/
theorem RowsApart.nests_false {c : Chart} {p : Pair} {ts : List Nat} (h : c.RowsApart p ts)
    {i : Nat} (hi : i ∈ ts) : c.nests (c.afterExits p ts) (c.tr i).targets = false := by
  refine Bool.eq_false_iff.2 fun hn => ?_
  obtain ⟨x, hx, hn⟩ := List.any_eq_true.1 hn
  obtain ⟨y, hy, hyx⟩ := List.any_eq_true.1 hn
  have hne : x ≠ y := fun e => by rw [e, c.not_desc_self] at hyx; cases hyx
  have := (h i hi x hx y hy hne).2.1
  rw [hyx] at this
  cases this

theorem row_targetList (hwf : c.WF) {i : Nat} (hi : i < c.tsize) :
    c.targetList (c.tr i).targets = true := by
  have := hwf.2.2 i hi
  simp only [transitionOk, Bool.and_eq_true] at this
  exact this.2

/-- A record the exits change is that of a history state whose parent exits. -/
theorem recordExits_changed (hwf : c.WF) {cfg exits : List Nat} {r : Record} {h q : Nat}
    (hh : c.isHistory h = true) (hq : c.parent h = some q)
    (hne : (c.recordExits cfg r exits).restores h ≠ r.restores h) : q ∈ exits := by
  refine Classical.byContradiction fun hn => hne ?_
  rw [restores_eq, restores_eq, c.recordExits_get? hwf]
  simp [hh, hq, hn]

/-- The rows of a microstep that change the configuration, each with its domain:
those with targets. -/
theorem mem_doms {r : Record} {ts : List Nat} {t : Transition} {d : Dom} :
    (t, d) ∈ (ts.map c.tr).filterMap (fun t =>
      if t.targets.isEmpty then none else (c.domain r t).map (t, ·)) ↔
      ∃ i ∈ ts, c.tr i = t ∧ t.targets ≠ [] ∧ c.domain r t = some d := by
  simp only [List.filterMap_map, List.mem_filterMap, Function.comp, Option.ite_none_left_eq_some,
    Option.map_eq_some_iff, List.isEmpty_iff, Prod.mk.injEq]
  refine exists_congr fun i => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h, _, hd, rfl, rfl⟩
    exact ⟨rfl, h, hd⟩
  · rintro ⟨rfl, h, hd⟩
    exact ⟨h, d, hd, rfl, rfl⟩

/-- The exit set, the domains and the record after the exits of the
transitions of a list that is free of conflict, each with its source active,
taken from a legal configuration: what `entrySet_spec` asks of the entry. -/
theorem microstep_domains (hwf : c.WF) {p : Pair}
    (hcfg : c.Legal p.config) (hsort : p.config.Pairwise (· < ·)) (hr : c.RecordGood p.history)
    (hinv : c.NestInv p.config p.history) {ts : List Nat}
    (hsel : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hcf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false))
    {doms : List (Transition × Dom)} (hdoms : (ts.map c.tr).filterMap (fun t =>
      if t.targets.isEmpty then none else (c.domain p.history t).map (t, ·)) = doms) :
    let exit := c.exitSet p.config p.history (ts.map c.tr)
    let r := c.recordExits p.config p.history exit.reverse
    (∀ x, x ∈ exit ↔ x ∈ p.config ∧ ∃ td ∈ doms, c.inside x td.2 = true) ∧
    (∀ td ∈ doms, ∀ a, td.2 = .state a → a ∈ p.config ∧ c.isCompound a = true) ∧
    doms.Pairwise (fun a b => c.DomApart a.2 b.2) ∧
    (∀ td1 ∈ doms, ∀ td2 ∈ doms, td1.2 = td2.2 ∨ c.DomApart td1.2 td2.2) ∧
    c.RecordGood r ∧
    c.NestInv (c.exitStates { config := p.config, history := p.history } exit).config r ∧
    (∀ td ∈ doms, c.NestBelow r td.2) ∧
    (c.HistorySeparated → c.RowsApart p ts) ∧
    (c.RowsApart p ts → ∀ td ∈ doms, (∀ x ∈ td.1.targets, x < c.size) ∧
      c.Compatible (c.effTargets r td.1.targets) ∧ td.1.targets ≠ [] ∧
      (td.2 = .root ∨ ∃ a, td.2 = .state a ∧ c.isCompound a = true) ∧
      ∀ y ∈ c.effTargets r td.1.targets, c.inside y td.2 = true) := by
  have x1 := (c.exitStates_config { config := p.config, history := p.history }
    (c.exitSet p.config p.history (ts.map c.tr)) (hsort.imp Nat.ne_of_lt)).1
  -- The exit set and the domains.
  have mem_doms : ∀ t d, (t, d) ∈ doms ↔
      ∃ i ∈ ts, c.tr i = t ∧ t.targets ≠ [] ∧ c.domain p.history t = some d :=
    fun t d => by rw [← hdoms, c.mem_doms]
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
  -- The domains are apart.
  have hpw : doms.Pairwise (fun a b => c.DomApart a.2 b.2) := by
    rw [← hdoms, List.filterMap_map]
    refine List.Pairwise.filterMap _ (fun i j ⟨hc, hi, hj⟩ b hb b' hb' => ?_)
      (hcf.imp_of_mem fun {i j} hi hj h => (⟨h, hi, hj⟩ : _ ∧ i ∈ ts ∧ j ∈ ts))
    simp only [Function.comp, Option.ite_none_left_eq_some, Option.map_eq_some_iff,
      List.isEmpty_iff] at hb hb'
    obtain ⟨hne1, d1, hd1, rfl⟩ := hb
    obtain ⟨hne2, d2, hd2, rfl⟩ := hb'
    exact c.domApart_of_conflict hc hne1 hne2 hd1 hd2
      (c.domain_active hwf hcfg (hsel i hi).1 hd1).2 (c.domain_active hwf hcfg (hsel j hj).1 hd2).2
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
    refine fun td htd => ⟨hinv1.1, fun q1 hin => hinv1.2 q1 fun hq => ?_⟩
    have hq' := (x1 q1).1 hq
    exact hq'.2 ((mem_exit q1).2 ⟨hq'.1, td, htd, hin⟩)
  refine ⟨mem_exit, fun ⟨t, d⟩ htd a ha => ?_, hpw, hrel, hr1, hinv1, hnb,
    fun hsep i hi => ?_, fun happ ⟨t, d⟩ htd => ?_⟩
  · obtain ⟨i, hi, rfl, -, hd⟩ := (mem_doms _ _).1 htd
    exact (c.domain_active hwf hcfg (hsel i hi).1 hd).1 a ha
  · by_cases hne : (c.tr i).targets = []
    · simp [Compatible, hne, effTargets, histFuel, effTargetsAux]
    have htl := c.row_targetList hwf (hsel i hi).2
    obtain ⟨d, hd⟩ : ∃ d, c.domain p.history (c.tr i) = some d :=
      c.domain_isSome hwf (fun x hx => c.targetList_lt htl hx) hne
    have htd := (mem_doms _ d).2 ⟨i, hi, rfl, hne, hd⟩
    have hins : ∀ x ∈ (c.tr i).targets, c.leaves (c.tr i) x = true →
        ∀ q, c.parent x = some q → c.inside q d = true := fun x hx hout _ hq =>
      c.parent_inside_domain hwf hr hd (fun x hx => c.targetList_lt htl hx) hx hout hq
    -- A parent that is active and inside the domain is exited, which records.
    have hex : c.Exited (c.recordExits p.config p.history
        (c.exitSet p.config p.history (ts.map c.tr)).reverse) p.config (c.tr i)
        (c.tr i).targets :=
      ⟨(hsel i hi).1, fun x hx hout hh q hq hqc => c.recordExits_fresh hwf hh hq
        (List.mem_reverse.2 ((mem_exit q).2 ⟨hqc, _, htd, hins x hx hout q hq⟩))
        (c.recordOf_ne_nil hwf hcfg hqc hq)⟩
    exact c.row_compat hwf hsep hr1 (hnb _ htd) (hsel i hi).2 htl hins hcfg hex
  · obtain ⟨i, hi, rfl, hne, hd⟩ := (mem_doms _ _).1 htd
    have htl := c.row_targetList hwf (hsel i hi).2
    refine ⟨fun x hx => c.targetList_lt htl hx, happ i hi, hne, c.domain_kind hd, ?_⟩
    refine c.eff_stays hwf hr hr1 hd (fun x hx => c.targetList_lt htl hx) fun h q hh hq hne => ?_
    obtain ⟨-, ⟨t', d'⟩, htd', hqi⟩ := (mem_exit q).1
      (List.mem_reverse.1 (c.recordExits_changed hwf hh hq hne))
    exact ⟨d', hqi, hrel (c.tr i, d) htd (t', d') htd'⟩

/-- The transitions of a list that is free of conflict, each with its source
active, taken from a legal configuration, keep the configuration in document
order, the record good and the records of nested parents agreeing, whatever
their targets stand for; and they keep the configuration legal when what they
enter is apart. -/
theorem microstep_keeps (hwf : c.WF) {p : Pair}
    (hcfg : c.Legal p.config) (hsort : p.config.Pairwise (· < ·)) (hr : c.RecordGood p.history)
    (hinv : c.NestInv p.config p.history) (ev : Option String) {ts : List Nat}
    (hsel : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hcf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false)) :
    (c.EntrySeparated → c.RowsApart p ts →
      c.Legal (c.microstepCore (Run.ofPair p) ev ts).config) ∧
    (c.microstepCore (Run.ofPair p) ev ts).config.Pairwise (· < ·) ∧
    c.RecordGood (c.microstepCore (Run.ofPair p) ev ts).history ∧
    c.NestInv (c.microstepCore (Run.ofPair p) ev ts).config
      (c.microstepCore (Run.ofPair p) ev ts).history := by
  simp only [Run.ofPair]
  obtain ⟨m1, m2, m3⟩ := c.microstepCore_facts { config := p.config, history := p.history } ev ts
  have hnd : p.config.Nodup := hsort.imp Nat.ne_of_lt
  obtain ⟨x1, x2, x3⟩ := c.exitStates_config { config := p.config, history := p.history }
    (c.exitSet p.config p.history (ts.map c.tr)) hnd
  rw [x3] at m1 m2
  -- The exit set and the domains.
  generalize hdoms : (ts.map c.tr).filterMap (fun t =>
    if t.targets.isEmpty then none else (c.domain p.history t).map (t, ·)) = doms at m2
  obtain ⟨mem_exit, hact, hpw, hrel, hr1, hinv1, hnb, -, hd⟩ :=
    c.microstep_domains hwf hcfg hsort hr hinv hsel hcf hdoms
  refine ⟨fun hent happ => ?_, m3 (x2 hsort), m1 ▸ hr1,
    by rw [m1]; exact hinv1.mono fun x hx => (m2 x).2 (Or.inl hx)⟩
  -- The entry.
  obtain ⟨e1, e2⟩ := c.entrySet_spec hwf hent hr1 doms hpw hnb (hd happ)
  -- Assemble.
  refine c.legal_after hwf hcfg (D := doms.map Prod.snd)
    (E := (c.entrySet (c.recordExits p.config p.history
      (c.exitSet p.config p.history (ts.map c.tr)).reverse) doms).states) ?_ ?_ ?_ ?_ fun x => ?_
  · intro d1 h1 d2 h2
    obtain ⟨td1, h1', rfl⟩ := List.mem_map.1 h1
    obtain ⟨td2, h2', rfl⟩ := List.mem_map.1 h2
    exact hrel td1 h1' td2 h2'
  · intro d hd a ha
    obtain ⟨td, htd, rfl⟩ := List.mem_map.1 hd
    exact hact td htd a ha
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

/-- On a chart that is `HistorySeparated` what the transitions enter is apart. -/
theorem rowsApart_of_separated (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair}
    (hcfg : c.Legal p.config) (hsort : p.config.Pairwise (· < ·)) (hr : c.RecordGood p.history)
    (hinv : c.NestInv p.config p.history) {ts : List Nat}
    (hsel : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hcf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false)) :
    c.RowsApart p ts :=
  (c.microstep_domains hwf hcfg hsort hr hinv hsel hcf rfl).2.2.2.2.2.2.2.1 hsep

/-- The transitions of a list that is free of conflict, each with its source
active, keep the configuration legal, in document order, the record good and
the records of nested parents agreeing. The selection is such a list, and so
is each part of it. -/
theorem microstep_good (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair}
    (hcfg : c.Legal p.config) (hsort : p.config.Pairwise (· < ·)) (hr : c.RecordGood p.history)
    (hinv : c.NestInv p.config p.history) (ev : Option String) {ts : List Nat}
    (hsel : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hcf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false)) :
    c.Legal (c.microstepCore (Run.ofPair p) ev ts).config ∧
    (c.microstepCore (Run.ofPair p) ev ts).config.Pairwise (· < ·) ∧
    c.RecordGood (c.microstepCore (Run.ofPair p) ev ts).history ∧
    c.NestInv (c.microstepCore (Run.ofPair p) ev ts).config
      (c.microstepCore (Run.ofPair p) ev ts).history :=
  let ⟨h1, h2⟩ := c.microstep_keeps hwf hcfg hsort hr hinv ev hsel hcf
  ⟨h1 hsep.entry (c.rowsApart_of_separated hwf hsep hcfg hsort hr hinv hsel hcf), h2⟩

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
  c.microstep_good hwf hsep hcfg hsort hr hinv ev (fun _ hi => c.select_source hwf hcfg hi)
    (c.select_conflictFree g p.config p.history ev)

/-- What each microstep of a run enters is apart. `Chart.HistorySeparated`
reads this off the lists of the chart. -/
def MeetsApart : Prop :=
  ∀ p, c.Reaches p → c.halted p.config = false → ∀ g ev,
    c.RowsApart p (c.select g p.config p.history ev)

/-- The four facts a run keeps hold of the first entry of a chart whose
entries by default are apart. -/
theorem reaches_good_first (hwf : c.WF) (hent : c.EntrySeparated) :
    c.Legal c.firstEntry.config ∧ c.firstEntry.config.Pairwise (· < ·) ∧
      c.RecordGood c.firstEntry.history ∧ c.NestInv c.firstEntry.config c.firstEntry.history := by
  have hchart := hwf.1
  simp only [chartOk, Bool.and_eq_true, decide_eq_true_eq] at hchart
  have hne : c.initial ≠ [] := by simpa using hchart.1.1.1.2
  obtain ⟨e1, e2⟩ := c.entrySet_spec hwf hent (c.recordGood_nil)
    [({ source := 0, targets := c.initial }, .root)] (List.pairwise_singleton _ _)
    (fun td _ => c.nestBelow_nil td.2)
    fun td htd => by
      rw [List.mem_singleton.1 htd]
      exact ⟨fun x hx => c.initial_lt hwf hx,
        fun x hx y hy => c.allApart_iff.1 hent.1 x hx y hy, hne,
        Or.inl rfl, fun _ _ => rfl⟩
  obtain ⟨f1, f2, f3⟩ := c.enterStates_config { config := [], history := [] }
    (c.entrySet [] [({ source := 0, targets := c.initial }, .root)])
  refine ⟨c.legal_of_below_root (e2 ({ source := 0, targets := c.initial }, .root) (by simp))
    fun x => ?_, f2 List.Pairwise.nil, ?_, ?_⟩
  · rw [firstEntry]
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

/-- The four facts a run keeps when what each microstep enters is apart; the
facts are at hand to show that it is. -/
theorem reaches_good_of (hwf : c.WF) (hent : c.EntrySeparated)
    (hrow : ∀ p, c.Reaches p → c.Legal p.config → p.config.Pairwise (· < ·) →
      c.RecordGood p.history → c.NestInv p.config p.history → c.halted p.config = false →
      ∀ g ev, c.RowsApart p (c.select g p.config p.history ev)) {p : Pair} (h : c.Reaches p) :
    c.Legal p.config ∧ p.config.Pairwise (· < ·) ∧ c.RecordGood p.history ∧
      c.NestInv p.config p.history := by
  induction h with
  | first => exact c.reaches_good_first hwf hent
  | @micro p g ev hp hh _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨k1, k2⟩ := c.microstep_keeps hwf h1 h2 h3 h4 ev
      (fun _ hi => c.select_source hwf h1 hi) (c.select_conflictFree g p.config p.history ev)
    exact ⟨k1 hent (hrow p hp h1 h2 h3 h4 hh g ev), k2⟩

/-- The four facts a run keeps: the configuration is legal and in document
order, the history record is good, and the records of nested parents agree
while the outer parent is not active. -/
theorem reaches_good (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (h : c.Reaches p) :
    c.Legal p.config ∧ p.config.Pairwise (· < ·) ∧ c.RecordGood p.history ∧
      c.NestInv p.config p.history :=
  c.reaches_good_of hwf hsep.entry (fun p _ h1 h2 h3 h4 _ g ev =>
    c.rowsApart_of_separated hwf hsep h1 h2 h3 h4 (fun _ hi => c.select_source hwf h1 hi)
      (c.select_conflictFree g p.config p.history ev)) h

theorem HistorySeparated.meetsApart (hwf : c.WF) (hsep : c.HistorySeparated) : c.MeetsApart :=
  fun p hp _ g ev =>
    let ⟨h1, h2, h3, h4⟩ := c.reaches_good hwf hsep hp
    c.rowsApart_of_separated hwf hsep h1 h2 h3 h4 (fun _ hi => c.select_source hwf h1 hi)
      (c.select_conflictFree g p.config p.history ev)

theorem MeetsApart.reaches_good (hwf : c.WF) (hent : c.EntrySeparated) (h : c.MeetsApart)
    {p : Pair} (hp : c.Reaches p) :
    c.Legal p.config ∧ p.config.Pairwise (· < ·) ∧ c.RecordGood p.history ∧
      c.NestInv p.config p.history :=
  c.reaches_good_of hwf hent (fun p hp _ _ _ _ hh => h p hp hh) hp

/-- **Every configuration a run reaches is legal.** On a chart that
`Chart.WF` admits and that is `Chart.HistorySeparated`, every configuration
`Chart.Reaches` records, microstep by microstep for any events and any
guards, is a legal state configuration in the sense of section 3.11. -/
theorem reaches_legal (hwf : c.WF) (hsep : c.HistorySeparated) {p : Pair} (h : c.Reaches p) :
    c.Legal p.config :=
  (c.reaches_good hwf hsep h).1

end Chart
end ScxmlCore
