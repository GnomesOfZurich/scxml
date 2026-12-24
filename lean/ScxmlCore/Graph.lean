import ScxmlCore.Steps

/-!
# The graph of the configurations a chart reaches

`Chart.graph` is the search of the crate's `configuration_graph`
(`src/interpret/reach.rs`): a breadth-first search over pairs of
configuration and record, from the chart's first entry, whose moves are
`Chart.moves`, one transition taken alone. Its nodes are numbered in the
order found and `bound` limits them.

When the search is complete, every pair a run reaches is a node
(`Chart.graph_reaches`) and every microstep from a node is a walk along the
edges, one for each transition it takes (`Chart.graph_microstep`). A
microstep that takes one transition is one edge (`Chart.graph_edge`); one
that takes more need not be (`ScxmlCore/Examples.lean`, "The graph").
-/

namespace ScxmlCore

/-- An edge: the transition taken from the node `source` to `target`. -/
structure Edge where
  source : Nat
  target : Nat
  transition : Nat
  deriving Repr, Inhabited, DecidableEq

/-- What the search found. `complete` is false when `bound` stopped it. -/
structure Graph where
  nodes : List Pair
  edges : List Edge := []
  complete : Bool := true
  deriving Repr, Inhabited, DecidableEq

/-- `Walk i ts j`: edges labelled `ts`, one after the other, lead from the
node `i` to the node `j`. -/
inductive Graph.Walk (g : Graph) : Nat → List Nat → Nat → Prop where
  | nil (i : Nat) : Walk g i [] i
  | cons {i j k t : Nat} {ts : List Nat} :
      ⟨i, j, t⟩ ∈ g.edges → Walk g j ts k → Walk g i (t :: ts) k

namespace Chart

variable (c : Chart)

/-- One move out of the node `i`: an edge, and a node when the pair is new.
A new pair past the bound stops the search. -/
def addMove (bound i : Nat) (g : Graph) (m : Nat × Pair) : Graph :=
  if !g.complete then g
  else match g.nodes.idxOf? m.2 with
    | some j => { g with edges := g.edges ++ [⟨i, j, m.1⟩] }
    | none =>
      if g.nodes.length ≥ bound then { g with complete := false }
      else { g with nodes := g.nodes ++ [m.2], edges := g.edges ++ [⟨i, g.nodes.length, m.1⟩] }

/-- The search from the node `i` on, whose moves out of a pair are `mv`. -/
def searchFrom (mv : Pair → List (Nat × Pair)) (bound : Nat) : Nat → Nat → Graph → Graph
  | 0, _, g => { g with complete := false }
  | fuel + 1, i, g =>
    match g.nodes[i]? with
    | none => g
    | some p =>
      let g := (mv p).foldl (addMove bound i) g
      if g.complete then searchFrom mv bound fuel (i + 1) g else g

/-- The graph of the pairs the search finds, at most `bound` of them, the
first included, which is held even when `bound` is 0. -/
def graph (bound : Nat) : Graph :=
  searchFrom c.moves bound (max bound 1 + 1) 0 { nodes := [c.firstEntry.pair] }

/-- The graph the crate builds of any chart: the same search over the moves
the interpreter takes (`Chart.legalMoves`), and nothing when it refuses the
first entry. -/
def legalGraph (bound : Nat) : Graph :=
  if c.legal c.firstEntry.config then
    searchFrom c.legalMoves bound (max bound 1 + 1) 0 { nodes := [c.firstEntry.pair] }
  else { nodes := [] }

/-! ## What the search keeps -/

/-- `g'` holds the nodes of `g`, with their numbers, and its edges. -/
def Extends (g g' : Graph) : Prop :=
  (∀ (i : Nat) p, g.nodes[i]? = some p → g'.nodes[i]? = some p) ∧ ∀ e ∈ g.edges, e ∈ g'.edges

theorem Extends.refl (g : Graph) : Extends g g := ⟨fun _ _ h => h, fun _ h => h⟩

theorem Extends.trans {a b g : Graph} (h1 : Extends a b) (h2 : Extends b g) : Extends a g :=
  ⟨fun i p h => h2.1 i p (h1.1 i p h), fun e h => h2.2 e (h1.2 e h)⟩

/-- The move `m` out of the node `i` is an edge to a node. -/
def HasMove (g : Graph) (i : Nat) (m : Nat × Pair) : Prop :=
  ∃ j : Nat, g.nodes[j]? = some m.2 ∧ ⟨i, j, m.1⟩ ∈ g.edges

theorem HasMove.mono {g g' : Graph} {i : Nat} {m : Nat × Pair} (h : HasMove g i m)
    (hg : Extends g g') : HasMove g' i m :=
  let ⟨j, h1, h2⟩ := h
  ⟨j, hg.1 j _ h1, hg.2 _ h2⟩

theorem getElem?_of_idxOf? {l : List Pair} {p : Pair} {j : Nat} (h : l.idxOf? p = some j) :
    l[j]? = some p := by
  obtain ⟨hj, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  rw [List.getElem?_eq_getElem hj]
  simpa using e

theorem getElem?_push {l : List Pair} {p q : Pair} {i : Nat} (h : l[i]? = some p) :
    (l ++ [q])[i]? = some p := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

theorem addMove_extends (bound i : Nat) (g : Graph) (m : Nat × Pair) :
    Extends g (addMove bound i g m) := by
  unfold addMove
  split
  · exact .refl g
  split
  · exact ⟨fun _ _ h => h, fun e h => List.mem_append_left _ h⟩
  · split
    · exact ⟨fun _ _ h => h, fun _ h => h⟩
    · exact ⟨fun _ _ h => getElem?_push h, fun e h => List.mem_append_left _ h⟩

theorem addMove_complete {bound i : Nat} {g : Graph} {m : Nat × Pair}
    (h : (addMove bound i g m).complete = true) :
    g.complete = true ∧ HasMove (addMove bound i g m) i m := by
  unfold addMove at h ⊢
  split
  · simp_all
  · rename_i hc
    refine ⟨by simpa using hc, ?_⟩
    simp only [hc, Bool.false_eq_true, ite_false] at h
    split
    · rename_i j hj
      exact ⟨j, getElem?_of_idxOf? hj, by simp⟩
    · rename_i hn
      simp only [hn] at h
      split
      · rename_i hb
        simp [hb] at h
      · exact ⟨g.nodes.length, by simp, by simp⟩

theorem addMoves_facts {bound i : Nat} : ∀ (l : List (Nat × Pair)) (g : Graph),
    Extends g (l.foldl (addMove bound i) g) ∧
      ((l.foldl (addMove bound i) g).complete = true →
        g.complete = true ∧ ∀ m ∈ l, HasMove (l.foldl (addMove bound i) g) i m)
  | [], g => ⟨.refl g, fun h => ⟨h, by simp⟩⟩
  | m :: l, g => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := addMoves_facts (bound := bound) (i := i) l (addMove bound i g m)
    refine ⟨(addMove_extends bound i g m).trans h1, fun h => ?_⟩
    obtain ⟨h3, h4⟩ := h2 h
    obtain ⟨h5, h6⟩ := addMove_complete h3
    refine ⟨h5, fun m' hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h6.mono h1
    · exact h4 m' hm

theorem searchFrom_facts (mv : Pair → List (Nat × Pair)) (bound : Nat) : ∀ (fuel i : Nat) (g : Graph),
    Extends g (searchFrom mv bound fuel i g) ∧
      ((searchFrom mv bound fuel i g).complete = true → ∀ (j : Nat) p, i ≤ j →
        (searchFrom mv bound fuel i g).nodes[j]? = some p →
          ∀ m ∈ mv p, HasMove (searchFrom mv bound fuel i g) j m)
  | 0, i, g => ⟨⟨fun _ _ h => h, fun _ h => h⟩, fun h => by cases h⟩
  | fuel + 1, i, g => by
    unfold searchFrom
    split
    · rename_i hn
      refine ⟨.refl g, fun _ j p hj hp => ?_⟩
      rw [List.getElem?_eq_none (Nat.le_trans (List.getElem?_eq_none_iff.1 hn) hj)] at hp
      cases hp
    · rename_i p hp
      dsimp only
      obtain ⟨h1, h2⟩ := addMoves_facts (bound := bound) (i := i) (mv p) g
      split
      · rename_i hc
        obtain ⟨h3, h4⟩ := searchFrom_facts mv bound fuel (i + 1)
          ((mv p).foldl (addMove bound i) g)
        refine ⟨h1.trans h3, fun h j q hj hq m hm => ?_⟩
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · rw [(h1.trans h3).1 i p hp] at hq
          cases hq
          exact ((h2 hc).2 m hm).mono h3
        · exact h4 h j q hj hq m hm
      · rename_i hc
        exact ⟨h1, fun h => absurd h hc⟩

/-- An invariant every move out of a node keeps holds of what the search
finds. -/
theorem searchFrom_inv {mv : Pair → List (Nat × Pair)} {bound : Nat} {P : Graph → Prop}
    (hP : ∀ (g : Graph) (i : Nat) p m, g.nodes[i]? = some p → m ∈ mv p → P g → P (addMove bound i g m))
    (hstop : ∀ g, P g → P { g with complete := false }) : ∀ (fuel i : Nat) (g : Graph),
      P g → P (searchFrom mv bound fuel i g)
  | 0, _, g, h => hstop g h
  | fuel + 1, i, g, h => by
    unfold searchFrom
    split
    · exact h
    · rename_i p hp
      dsimp only
      have : ((mv p).foldl (addMove bound i) g).nodes[i]? = some p ∧
          P ((mv p).foldl (addMove bound i) g) :=
        foldl_inv (fun g : Graph => g.nodes[i]? = some p ∧ P g) ⟨hp, h⟩ fun g m hm hg =>
          ⟨(addMove_extends bound i g m).1 i p hg.1, hP g i p m hg.1 hm hg.2⟩
      split
      · exact searchFrom_inv hP hstop fuel (i + 1) _ this.2
      · exact this.2

/-- What a search holds from one node `p0`: each edge is a move between its
nodes, and each node has a property `Q` that `p0` has and every move keeps. -/
theorem searchFrom_sound (mv : Pair → List (Nat × Pair)) (Q : Pair → Prop)
    (hQ : ∀ p t q, Q p → (t, q) ∈ mv p → Q q) {p0 : Pair} (h0 : Q p0) (bound fuel : Nat) :
    (∀ e ∈ (searchFrom mv bound fuel 0 { nodes := [p0] }).edges, ∃ p q,
      (searchFrom mv bound fuel 0 { nodes := [p0] }).nodes[e.source]? = some p ∧
      (searchFrom mv bound fuel 0 { nodes := [p0] }).nodes[e.target]? = some q ∧
      (e.transition, q) ∈ mv p) ∧
    ∀ p ∈ (searchFrom mv bound fuel 0 { nodes := [p0] }).nodes, Q p := by
  refine searchFrom_inv (P := fun g => (∀ e ∈ g.edges, ∃ p q, g.nodes[e.source]? = some p ∧
      g.nodes[e.target]? = some q ∧ (e.transition, q) ∈ mv p) ∧
    ∀ p ∈ g.nodes, Q p) (fun g i p m hp hm ⟨h1, h2⟩ => ?_)
    (fun _ h => h) _ 0 _ ⟨by simp, fun p hp => ?_⟩
  · unfold addMove
    split
    · exact ⟨h1, h2⟩
    split
    · rename_i j hj
      refine ⟨fun e he => ?_, h2⟩
      rcases List.mem_append.1 he with he | he
      · exact h1 e he
      · cases List.mem_singleton.1 he
        exact ⟨p, m.2, hp, getElem?_of_idxOf? hj, hm⟩
    · split
      · exact ⟨h1, h2⟩
      · refine ⟨fun e he => ?_, fun q hq => ?_⟩
        · rcases List.mem_append.1 he with he | he
          · obtain ⟨p, q, h3, h4, h5⟩ := h1 e he
            exact ⟨p, q, getElem?_push h3, getElem?_push h4, h5⟩
          · cases List.mem_singleton.1 he
            exact ⟨p, m.2, getElem?_push hp, by simp, hm⟩
        · rcases List.mem_append.1 hq with hq | hq
          · exact h2 q hq
          · cases List.mem_singleton.1 hq
            exact hQ p m.1 m.2 (h2 p (List.mem_of_getElem? hp)) hm
  · cases List.mem_singleton.1 hp
    exact h0

/-! ## What the graph holds -/

/-- The node 0 is the first entry. -/
theorem graph_first (bound : Nat) : (c.graph bound).nodes[0]? = some c.firstEntry.pair :=
  (searchFrom_facts c.moves bound _ 0 _).1.1 0 _ rfl

/-- **A complete graph holds every move.** Each move out of a node is an edge
to a node. -/
theorem graph_moves {bound : Nat} (h : (c.graph bound).complete = true) {i : Nat} {p : Pair}
    (hp : (c.graph bound).nodes[i]? = some p) {t : Nat} {q : Pair} (hm : (t, q) ∈ c.moves p) :
    ∃ j : Nat, (c.graph bound).nodes[j]? = some q ∧ ⟨i, j, t⟩ ∈ (c.graph bound).edges :=
  (searchFrom_facts c.moves bound _ 0 _).2 h i p (Nat.zero_le i) hp _ hm

/-- A path of moves from a node is a walk in a complete graph. -/
theorem graph_path {bound : Nat} (h : (c.graph bound).complete = true) {p q : Pair}
    {ts : List Nat} (hp : c.Path p ts q) : ∀ {i : Nat}, (c.graph bound).nodes[i]? = some p →
      ∃ j : Nat, (c.graph bound).nodes[j]? = some q ∧ (c.graph bound).Walk i ts j := by
  induction hp with
  | nil => exact fun hi => ⟨_, hi, .nil _⟩
  | cons hm _ ih =>
    intro i hi
    obtain ⟨j, hj, he⟩ := c.graph_moves h hi hm
    obtain ⟨k, hk, hw⟩ := ih hj
    exact ⟨k, hk, .cons he hw⟩

/-- **Every pair a run reaches is a node** of a complete graph. -/
theorem graph_reaches (hwf : c.WF) (hsep : c.HistorySeparated) {bound : Nat}
    (h : (c.graph bound).complete = true) {p : Pair} (hp : c.Reaches p) :
    ∃ i : Nat, (c.graph bound).nodes[i]? = some p :=
  let ⟨_, hpath⟩ := c.reaches_path hwf hsep hp
  let ⟨j, hj, _⟩ := c.graph_path h hpath (c.graph_first bound)
  ⟨j, hj⟩

/-- **Every microstep is a walk** in a complete graph, with one edge for each
transition it takes: those without a target first, then the others in the
order the microstep takes them. -/
theorem graph_microstep (hwf : c.WF) (hsep : c.HistorySeparated) {bound : Nat}
    (h : (c.graph bound).complete = true) {p : Pair} (hp : c.Reaches p)
    (hh : c.halted p.config = false) (g : Guards) (ev : Option String) {i : Nat}
    (hi : (c.graph bound).nodes[i]? = some p) :
    ∃ j : Nat, (c.graph bound).nodes[j]? =
        some (c.microstepCore (Run.ofPair p) ev (c.select g p.config p.history ev)).pair ∧
      (c.graph bound).Walk i (c.oneByOne (c.select g p.config p.history ev)) j :=
  c.graph_path h (c.microstep_path hwf hsep hp hh g ev) hi

/-- **A microstep that takes one transition is an edge** of a complete graph,
labelled by that transition. -/
theorem graph_edge (hwf : c.WF) (hsep : c.HistorySeparated) {bound : Nat}
    (h : (c.graph bound).complete = true) {p : Pair} (hp : c.Reaches p)
    (hh : c.halted p.config = false) {g : Guards} {ev : Option String} {t : Nat}
    (ht : c.select g p.config p.history ev = [t]) {i : Nat}
    (hi : (c.graph bound).nodes[i]? = some p) :
    ∃ j : Nat, (c.graph bound).nodes[j]? = some (c.microstepCore (Run.ofPair p) ev [t]).pair ∧
      ⟨i, j, t⟩ ∈ (c.graph bound).edges :=
  c.graph_moves h hi (c.microstep_move hwf hsep hp hh ht)

/-- **The graph holds nothing else**, complete or not: each edge is a move
between its nodes, and each node is at the end of a path of moves from the
first entry. -/
theorem graph_sound (bound : Nat) :
    (∀ e ∈ (c.graph bound).edges, ∃ p q, (c.graph bound).nodes[e.source]? = some p ∧
      (c.graph bound).nodes[e.target]? = some q ∧ (e.transition, q) ∈ c.moves p) ∧
    ∀ p ∈ (c.graph bound).nodes, ∃ ts, c.Path c.firstEntry.pair ts p :=
  searchFrom_sound c.moves (fun p => ∃ ts, c.Path c.firstEntry.pair ts p)
    (fun _ _ _ ⟨_, h⟩ hm => ⟨_, h.append (.cons hm (.nil _))⟩) ⟨[], .nil _⟩ bound _

/-- **Every node of the graph is a legal configuration**, those no run
reaches included. -/
theorem graph_legal (hwf : c.WF) (hsep : c.HistorySeparated) {bound : Nat} {p : Pair}
    (hp : p ∈ (c.graph bound).nodes) : c.Legal p.config :=
  let ⟨_, h⟩ := (c.graph_sound bound).2 p hp
  (h.kept c hwf hsep (Reaches.first.kept c hwf hsep)).legal

/-! ## The bound -/

theorem addMove_bound {bound i : Nat} {g : Graph} {m : Nat × Pair}
    (hl : g.nodes.length ≤ max bound 1) (hc : g.complete = false → bound ≤ g.nodes.length) :
    (addMove bound i g m).nodes.length ≤ max bound 1 ∧
      ((addMove bound i g m).complete = false → bound ≤ (addMove bound i g m).nodes.length) := by
  unfold addMove
  split
  · exact ⟨hl, hc⟩
  split
  · exact ⟨hl, hc⟩
  · split
    · exact ⟨hl, fun _ => ‹_›⟩
    · rename_i h1 _ _ _
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun h => ?_⟩
      simp [show g.complete = false from h] at h1

theorem searchFrom_bound (mv : Pair → List (Nat × Pair)) (bound : Nat) : ∀ (fuel i : Nat) (g : Graph),
    g.nodes.length ≤ max bound 1 → g.complete = true → i ≤ g.nodes.length →
      max bound 1 < fuel + i → (searchFrom mv bound fuel i g).complete = false →
        bound ≤ (searchFrom mv bound fuel i g).nodes.length
  | 0, i, g, hl, _, hi, hf, _ => by omega
  | fuel + 1, i, g, hl, hc, hi, hf, h => by
    unfold searchFrom at h ⊢
    split
    · rename_i hn
      simp [hn, hc] at h
    · rename_i p hp
      simp only [hp] at h
      dsimp only
      obtain ⟨h1, h2⟩ := foldl_inv (fun g : Graph => g.nodes.length ≤ max bound 1 ∧
          (g.complete = false → bound ≤ g.nodes.length)) (l := mv p)
        (f := addMove bound i) (b := g) ⟨hl, fun h => by simp [hc] at h⟩
        fun g m _ hg => addMove_bound hg.1 hg.2
      have hlt : i < ((mv p).foldl (addMove bound i) g).nodes.length :=
        (List.getElem?_eq_some_iff.1 ((addMoves_facts (bound := bound) (i := i) (mv p) g).1.1 i p hp)).1
      split
      · rename_i hc'
        simp only [hc', ite_true] at h
        exact searchFrom_bound mv bound fuel (i + 1) _ h1 hc' hlt (by omega) h
      · rename_i hc'
        exact h2 (by simpa using hc')

/-- **Only the bound stops the search.** A graph that is not complete holds as
many nodes as the bound allows. -/
theorem graph_bound {bound : Nat} (h : (c.graph bound).complete = false) :
    bound ≤ (c.graph bound).nodes.length :=
  searchFrom_bound c.moves bound _ 0 _ (by simp only [List.length_singleton]; omega) rfl
    (Nat.zero_le _) (by omega) h

end Chart
end ScxmlCore
