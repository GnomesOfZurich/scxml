import ScxmlCore.LegalGraph
import ScxmlCore.Equivalent
import ScxmlCore.Exact

/-!
# What the crate refuses

The interpreter and the generated engines take a microstep when it ends in a
legal configuration and no row of it has a target below another one, each
history state replaced (`Chart.Accepts`). `Chart.accepts_iff_rowsApart` says
what that is, on a chart that is `Chart.WF` and whose entries by default are
apart (`Chart.EntrySeparated`), as every theorem below asks: every two targets of a row, each history state replaced, are
apart, which is section 3.11's legal state specification
(`Chart.RowsApart`). So the crate refuses a microstep exactly when a row of
it stands for a list the recommendation calls illegal.

`Chart.runsApart_iff_accepts` says it of whole runs: the search
`Chart.runsApart` finds nothing exactly when the crate refuses no microstep
of any run.

What is entered then never depends on the order of a list
(`Chart.Relisted.rowsApart_iff`, `Chart.Relisted.microstepCore_of_rows`), and
two charts that are `Chart.alike` take the same steps and refuse the same
ones, whatever their history states (`Chart.alike_steps`,
`Chart.alike_reaches`).
-/

namespace ScxmlCore
namespace Chart

variable (c : Chart)

/-! ## A target is entered -/

/-- An entry of a state or of the ancestors of a state takes no state out. -/
theorem entry_grows (r : Record) (d : Dom) : ∀ f : Nat,
    (∀ s (e : Entering), ∀ x ∈ e.states, x ∈ (c.addDesc r d f s e).states) ∧
      ∀ s stop (e : Entering), ∀ x ∈ e.states, x ∈ (c.addAnc r d f s stop e).states
  | 0 => ⟨fun _ _ _ h => h, fun _ _ _ _ h => h⟩
  | f + 1 => by
    obtain ⟨ihD, ihA⟩ := entry_grows r d f
    have fold : ∀ {F : Entering → Nat → Entering} (l : List Nat),
        (∀ e, ∀ y ∈ l, ∀ x ∈ e.states, x ∈ (F e y).states) →
        ∀ e : Entering, ∀ x ∈ e.states, x ∈ (l.foldl F e).states := fun l h e x hx =>
      foldl_inv (fun e => x ∈ e.states) hx fun e y hy he => h e y hy x he
    have regions : ∀ s (e : Entering), ∀ x ∈ e.states, x ∈ ((c.childStates s).foldl (fun e ch =>
        if e.states.any (fun x => c.isDescendant x ch) then e
        else c.addDesc r d f ch e) e).states := fun s => fold _ fun e ch _ x hx => by
      split
      · exact hx
      · exact ihD ch e x hx
    refine ⟨fun s e x hx => ?_, fun s stop e x hx => ?_⟩
    · rw [addDesc]
      split
      · exact hx
      have hx : x ∈ ins s e.states := (mem_ins ..).2 (.inr hx)
      dsimp only
      split
      · exact fold _ (fun e y _ => ihA y _ e) _ x (fold _ (fun e y _ => ihD y e) _ x hx)
      · split
        · exact regions s _ x hx
        · exact hx
    · rw [addAnc]
      refine fold _ (fun e a _ x hx => ?_) e x hx
      have hx : x ∈ ins a e.states := (mem_ins ..).2 (.inr hx)
      dsimp only
      split
      · exact regions a _ x hx
      · exact hx

/-- An entry of a state that is no history state enters it. -/
theorem entry_enters (r : Record) (d : Dom) {f s : Nat} (hs : c.isHistory s = false)
    (e : Entering) : s ∈ (c.addDesc r d (f + 1) s e).states := by
  have hx : s ∈ ins s e.states := (mem_ins ..).2 (.inl rfl)
  have fold : ∀ {F : Entering → Nat → Entering} (l : List Nat),
      (∀ e, ∀ y ∈ l, s ∈ e.states → s ∈ (F e y).states) →
      ∀ e : Entering, s ∈ e.states → s ∈ (l.foldl F e).states := fun l h e hx =>
    foldl_inv (fun e => s ∈ e.states) hx fun e y hy he => h e y hy he
  rw [addDesc, ite_eq_right (by simp [hs])]
  dsimp only
  split
  · exact fold _ (fun e y _ => (c.entry_grows r d f).2 y _ e s) _
      (fold _ (fun e y _ => (c.entry_grows r d f).1 y e s) _ hx)
  · split
    · refine fold _ (fun e ch _ hx => ?_) _ hx
      split
      · exact hx
      · exact (c.entry_grows r d f).1 ch e s hx
    · exact hx

/-- A row enters each target it stands for. -/
theorem enterRow_targets {r : Record} {td : Transition × Dom} (e : Entering) {y : Nat}
    (hy : y ∈ c.effTargets r td.1.targets) (hh : c.isHistory y = false) :
    y ∈ (c.enterRow r e td).states := by
  obtain ⟨f, hf⟩ : ∃ f, c.entryFuel = f + 1 := ⟨c.entryFuel - 1, by
    have := Embeds.entryFuel_big c
    omega⟩
  have grow := c.entry_grows r td.2 c.entryFuel
  have desc : ∀ (l : List Nat) (e : Entering), y ∈ l →
      y ∈ (l.foldl (fun e s => c.addDesc r td.2 c.entryFuel s e) e).states := by
    intro l
    induction l with
    | nil => exact fun _ h => nomatch h
    | cons a l ih =>
      intro e h
      rcases List.mem_cons.1 h with rfl | h
      · rw [List.foldl_cons]
        refine foldl_inv (fun e : Entering => y ∈ e.states) ?_ fun e s _ he => grow.1 s e y he
        rw [hf]
        exact c.entry_enters r td.2 hh e
      · exact ih _ h
  exact foldl_inv (fun e : Entering => y ∈ e.states) (desc _ _ hy) fun e s _ he =>
    grow.2 s _ e y he

/-! ## What the crate accepts -/

/-- Each state a row stands for is active after the microstep. -/
theorem targets_active (hwf : c.WF) {p : Pair} (hp : c.Kept p) {ts : List Nat}
    (hs : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false)) {i : Nat}
    (hi : i ∈ ts) {y : Nat} (hy : y ∈ c.effTargets (c.afterExits p ts) (c.tr i).targets) :
    y ∈ (c.taken p ts).config := by
  have hne : (c.tr i).targets ≠ [] := fun e => by
    rw [e] at hy
    simp [effTargets, histFuel, effTargetsAux] at hy
  rw [← c.taken_history hp.sorted, c.taken_targeted hp.sorted] at hy
  rw [c.taken_targeted hp.sorted]
  have hi : i ∈ ts.filter fun t => !(c.tr t).targets.isEmpty :=
    List.mem_filter.2 ⟨hi, by simpa using hne⟩
  have h : c.Together p (ts.filter fun t => !(c.tr t).targets.isEmpty) :=
    ⟨fun i hi => by simpa using (List.mem_filter.1 hi).2,
      fun i hi => hs i (List.mem_filter.1 hi).1, hf.filter _⟩
  generalize ts.filter (fun t => !(c.tr t).targets.isEmpty) = ts at hy hi h
  obtain ⟨d, hd⟩ := c.exists_domain hwf p.history (h.source i hi).2 hne
  obtain ⟨-, -, fits, hmem⟩ := c.taken_facts hwf hp h
  have hr := (hp.stored c hwf h.source h.free).2.1
  refine (hmem y).2 (.inr ⟨i, d, ⟨hi, hd⟩, c.enterRow_targets {} hy ?_⟩)
  exact ((c.eff_facts hwf hr _ _ _ (Call.top c hwf (fits i d ⟨hi, hd⟩).1)).1 y hy).2.1

/-- What an accepted microstep enters is apart. -/
theorem Accepts.rowsApart (hwf : c.WF) {p : Pair} (hp : c.Kept p) {ts : List Nat}
    (hs : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false))
    (h : c.Accepts p ts) : c.RowsApart p ts := by
  intro i hi x hx y hy hne
  have hn := h.2 i hi
  rw [c.taken_history hp.sorted] at hn
  have below : ∀ x ∈ c.effTargets (c.afterExits p ts) (c.tr i).targets,
      ∀ y ∈ c.effTargets (c.afterExits p ts) (c.tr i).targets, c.isDescendant y x = false :=
    fun x hx y hy => Bool.eq_false_iff.2 fun hd => Bool.eq_false_iff.1 hn
      (List.any_eq_true.2 ⟨x, hx, List.any_eq_true.2 ⟨y, hy, hd⟩⟩)
  exact h.1.apart hwf (c.targets_active hwf hp hs hf hi hx) (c.targets_active hwf hp hs hf hi hy)
    (below y hy x hx) (below x hx y hy) hne

/-- **The crate accepts a microstep exactly when what each row of it enters
is apart**, from any pair with the facts a run of the interpreter keeps
(`Chart.LegalReaches.kept`), on a chart whose entries by default are apart. -/
theorem accepts_iff_rowsApart (hwf : c.WF) (hent : c.EntrySeparated) {p : Pair} (hp : c.Kept p)
    {ts : List Nat} (hs : ∀ i ∈ ts, (c.tr i).source ∈ p.config ∧ i < c.tsize)
    (hf : ts.Pairwise (fun a b => c.conflict p.config p.history a b = false)) :
    c.Accepts p ts ↔ c.RowsApart p ts :=
  ⟨Accepts.rowsApart c hwf hp hs hf, fun h =>
    ⟨(c.microstep_keeps hwf hp.legal hp.sorted hp.record hp.nested none hs hf).1 hent h,
      fun i hi => by
        rw [c.taken_history hp.sorted]
        exact h.nests_false hi⟩⟩

/-- The interpreter accepts every microstep of every run exactly when what
each microstep enters is apart. -/
theorem meetsApart_iff_accepts (hwf : c.WF) (hent : c.EntrySeparated) :
    c.MeetsApart ↔ ∀ p, c.LegalReaches p → c.halted p.config = false → ∀ g ev,
      c.Accepts p (c.select g p.config p.history ev) := by
  have iff_ := fun {p : Pair} (hk : c.Kept p) g ev =>
    c.accepts_iff_rowsApart hwf hent hk (fun _ hi => c.select_source hwf hk.legal hi)
      (c.select_conflictFree g p.config p.history ev)
  refine ⟨fun h p hp hh g ev => (iff_ (hp.kept c hwf) g ev).2 (h p hp.reaches hh g ev),
    fun h p hp => ?_⟩
  have hp : c.LegalReaches p := by
    induction hp with
    | first => exact .first (c.reaches_good_first hwf hent).1
    | micro g ev _ hh hs ih => exact .micro g ev ih hh hs (h _ ih hh g ev)
  exact fun hh g ev => (iff_ (hp.kept c hwf) g ev).1 (h p hp hh g ev)

/-- **`Chart.runsApart` holds exactly when the crate refuses no microstep of
any run.** -/
theorem runsApart_iff_accepts (hwf : c.WF) (hent : c.EntrySeparated) :
    c.runsApart = true ↔ ∀ p, c.LegalReaches p → c.halted p.config = false → ∀ g ev,
      c.Accepts p (c.select g p.config p.history ev) :=
  (c.runsApart_iff hwf hent).trans (c.meetsApart_iff_accepts hwf hent)

/-- A search of the runs that ends answers so under any bound. -/
theorem accepts_of_complete (hwf : c.WF) (hent : c.EntrySeparated) {bound : Nat}
    (hc : (c.runGraph bound).complete = true) :
    c.apartFrom (c.runGraph bound) = true ↔
      ∀ p, c.LegalReaches p → c.halted p.config = false → ∀ g ev,
        c.Accepts p (c.select g p.config p.history ev) :=
  (c.meetsApart_iff_of_complete hwf hent hc).trans (c.meetsApart_iff_accepts hwf hent)

/-! ## The order of a list -/

namespace Relisted

variable {c} {c' : Chart} (R : c.Relisted c')
include R

/-- What a microstep enters is apart whatever the order of the lists. -/
theorem rowsApart_iff {p : Pair} {ts : List Nat} : c'.RowsApart p ts ↔ c.RowsApart p ts := by
  have hrec : c'.afterExits p ts = c.afterExits p ts := by
    unfold afterExits
    rw [R.recordExits_eq, R.exitSet_eq]
  have happ : c'.Apart = c.Apart := by
    funext x y
    simp only [Apart, commonParallel, nearestCommon, R.isDescendant_eq, R.ancestors_eq,
      R.isParallel_eq]
  unfold RowsApart Compatible
  rw [hrec, happ]
  refine forall₂_congr fun i _ => ?_
  have h := R.effTargets_same (c.afterExits p ts) (R.targets i)
  exact ⟨fun H x hx y hy => H x ((h x).2 hx) y ((h y).2 hy),
    fun H x hx y hy => H x ((h x).1 hx) y ((h y).1 hy)⟩

end Relisted

/-! ## Two charts that are one but for the numbers -/

namespace Renames

variable {c} {d : Chart} {φ τ : Nat → Nat} (R : Renames c d φ τ)
include R

theorem commonParallel_eq (hc : c.WF) (x y : Nat) :
    d.commonParallel (φ x) (φ y) = c.commonParallel x y := by
  have : d.nearestCommon (φ x) (φ y) = (c.nearestCommon x y).map φ := by
    unfold nearestCommon
    rw [R.ancestors_eq hc, List.find?_map]
    refine congrArg (Option.map φ) (congrArg (List.find? · _) (funext fun a => ?_))
    exact R.isDescendant_eq hc y a
  unfold commonParallel
  rw [this]
  cases c.nearestCommon x y with
  | none => rfl
  | some a => exact R.isParallel_eq a

theorem apart_iff (hc : c.WF) {x y : Nat} : d.Apart (φ x) (φ y) ↔ c.Apart x y := by
  simp only [Apart, R.isDescendant_eq hc, R.commonParallel_eq hc]

/-- What a microstep enters is apart in the one chart as in the other. -/
theorem rowsApart_iff (hc : c.WF) {run' run : Run} (h : Follows φ τ run' run)
    (hk : ∀ a ∈ run.config, ∀ b ∈ run.config, a < b → φ a < φ b) {ts : List Nat}
    (hlist : Listed c ts) : d.RowsApart run'.pair (ts.map τ) ↔ c.RowsApart run.pair ts := by
  have hrec : Holds φ (d.afterExits run'.pair (ts.map τ)) (c.afterExits run.pair ts) := by
    unfold afterExits
    have e := (R.exit_entry hc h hk hlist).1
    simp only [Run.pair]
    rw [e, h.config, ← List.map_reverse]
    exact R.recordExits_holds hc _ _ h.history
  simp only [RowsApart, List.forall_mem_map]
  refine forall₂_congr fun i hi => ?_
  obtain ⟨s, hs⟩ := hlist i hi
  rw [R.targets s i hs, R.effTargets_eq hrec]
  simp only [Compatible, List.forall_mem_map, R.apart_iff hc]
  exact ⟨fun H x hx y hy hne => H x hx y hy fun e => hne (R.inj _ _ e),
    fun H x hx y hy hne => H x hx y hy fun e => hne (e ▸ rfl)⟩

end Renames

/-! ## Charts that are alike -/

/-- The first entry is legal when the entries by default are apart. -/
theorem firstEntry_legal (hwf : c.WF) (hent : c.EntrySeparated) :
    c.Legal c.firstEntry.config :=
  (c.reaches_good_first hwf hent).1

variable {c} {d : Chart}

/-- **Two charts that are alike take the same steps, and the crate refuses
the same ones.** `φ` moves the states of `c` to those of `d` with the same
ids, `τ` its transitions. From two runs that are one but for `φ` and `τ`,
each in a pair its interpreter reaches: the selection is the same, a
microstep is refused in both or in neither, and one that is taken ends in
runs that are one again. The first entries are such runs. -/
theorem alike_steps (hc : c.WF) (hd : d.WF) (hce : c.EntrySeparated) (hde : d.EntrySeparated)
    (h : c.alike d = true) : ∃ φ τ : Nat → Nat, (∀ s, (d.st (φ s)).id = (c.st s).id) ∧
      (∀ cfg, d.halted (cfg.map φ) = c.halted cfg) ∧
      Renames.Follows φ τ d.firstEntry c.firstEntry ∧
      ∀ {run' run : Run}, Renames.Follows φ τ run' run → c.Kept run.pair → d.Kept run'.pair →
        ∀ (g : Guards) (ev ev' : Option String),
          d.select g run'.config run'.history ev =
            (c.select g run.config run.history ev).map τ ∧
          (d.Accepts run'.pair (d.select g run'.config run'.history ev) ↔
            c.Accepts run.pair (c.select g run.config run.history ev)) ∧
          (c.Accepts run.pair (c.select g run.config run.history ev) →
            Renames.Follows φ τ
              (d.microstepCore run' ev' (d.select g run'.config run'.history ev))
              (c.microstepCore run ev' (c.select g run.config run.history ev))) := by
  have S := d.listedBy_relisted fun s => c.states.toList.findIdx (·.id == (d.st s).id)
  obtain ⟨R, hk⟩ := equivalent_renames hc h
  generalize byList (c.matchedStates _) = φ, byList (c.matchedRows _) = τ at R hk
  refine ⟨φ, τ, fun s => ?_, fun cfg => ?_, ?_, fun {run' run} hf hp hp' g ev ev' => ?_⟩
  · rw [← R.id s]
    exact (congrArg State.id (S.st _) :).symm
  · rw [← R.halted_eq cfg, S.halted_eq]
  · rw [← S.firstEntry_eq hd hde]
    exact R.firstEntry_follows hc (hk _ (c.firstEntry_legal hc hce)).states
  · have hs := (R.select_eq hc hf.history g run.config ev)
    rw [← hf.config, S.select_eq] at hs
    have hlist : Renames.Listed c (c.select g run.config run.history ev) := fun t ht =>
      have ⟨_, _, a, _, h⟩ := Renames.select_from ht
      ⟨a, h⟩
    have hK := hk _ hp.legal
    have a1 := c.accepts_iff_rowsApart hc hce hp
      (fun _ hi => c.select_source hc hp.legal hi) (c.select_conflictFree g _ _ ev)
    have a2 := d.accepts_iff_rowsApart hd hde hp'
      (fun _ hi => d.select_source hd hp'.legal hi) (d.select_conflictFree g _ _ ev)
    have rows := R.rowsApart_iff hc hf hK.states hlist
    rw [S.rowsApart_iff, ← hs] at rows
    refine ⟨hs, a2.trans (rows.trans a1.symm), fun ha => ?_⟩
    have hl : c.Legal (c.microstepCore run ev' (c.select g run.config run.history ev)).config := by
      have e := congrArg Pair.config (microstepCore_pair (c := c) hp.sorted ev'
        (c.select g run.config run.history ev))
      exact (congrArg c.Legal e).mpr ha.1
    have hm := R.microstepCore_follows hc hf hK g ev ev' (hk _ hl).states
    have e := S.microstepCore_of_rows (run := run') hd hde hp'.legal hp'.sorted hp'.record
      hp'.nested (fun _ hi => d.select_source hd hp'.legal hi) (d.select_conflictFree g _ _ ev)
      (rows.2 (a1.1 ha)) ev'
    rw [S.select_eq] at hm
    exact e ▸ hm

/-- **Two charts that are alike reach the same pairs** by the runs of the
interpreter: each pair of the one has a pair of the other with the same ids
active in the same order and the same record, moved by `φ`. -/
theorem alike_reaches (hc : c.WF) (hd : d.WF) (hce : c.EntrySeparated) (hde : d.EntrySeparated)
    (h : c.alike d = true) : ∃ φ : Nat → Nat, (∀ s, (d.st (φ s)).id = (c.st s).id) ∧
      (∀ p, c.LegalReaches p → ∃ p', d.LegalReaches p' ∧ p'.config = p.config.map φ ∧
        Renames.Holds φ p'.history p.history) ∧
      ∀ p', d.LegalReaches p' → ∃ p, c.LegalReaches p ∧ p'.config = p.config.map φ ∧
        Renames.Holds φ p'.history p.history := by
  obtain ⟨φ, τ, hid, hhalt, h0, step⟩ := alike_steps hc hd hce hde h
  have follows : ∀ {p' p : Pair}, p'.config = p.config.map φ →
      Renames.Holds φ p'.history p.history →
      Renames.Follows φ τ (Run.ofPair p') (Run.ofPair p) := fun h1 h2 =>
    ⟨h1, h2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨φ, hid, fun p hp => ?_, fun p' hp' => ?_⟩
  · induction hp with
    | first => exact ⟨_, .first (d.firstEntry_legal hd hde), h0.config, h0.history⟩
    | @micro p g ev hp hh hne ha ih =>
      obtain ⟨p', hp', e1, e2⟩ := ih
      obtain ⟨h1, h2, h3⟩ := step (follows e1 e2) (hp.kept c hc) (hp'.kept d hd) g ev ev
      have h3 := h3 ha
      refine ⟨_, .micro g ev hp' (by rw [e1, hhalt, hh]) (fun e => hne ?_) (h2.2 ha),
        h3.config, h3.history⟩
      exact List.map_eq_nil_iff.1 (h1.symm.trans e)
  · induction hp' with
    | first => exact ⟨_, .first (c.firstEntry_legal hc hce), h0.config, h0.history⟩
    | @micro p' g ev hp' hh hne ha ih =>
      obtain ⟨p, hp, e1, e2⟩ := ih
      obtain ⟨h1, h2, h3⟩ := step (follows e1 e2) (hp.kept c hc) (hp'.kept d hd) g ev ev
      have ha := h2.1 ha
      have h3 := h3 ha
      refine ⟨_, .micro g ev hp (by rw [← hhalt, ← e1, hh]) (fun e => hne ?_) ha,
        h3.config, h3.history⟩
      exact h1.trans (List.map_eq_nil_iff.2 e)

end Chart
end ScxmlCore
