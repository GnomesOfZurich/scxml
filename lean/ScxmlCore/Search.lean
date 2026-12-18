import ScxmlCore.Lemmas

/-!
# The validator's search computes the closure

`Chart.closure`, the worklist search the validator runs, returns exactly the
states of the six-clause closure `Chart.InClosure` on a well-formed chart
(`Chart.mem_closure_iff`).

The proof keeps an invariant of the search: the reached list has no repeats,
holds positions in range and only states of the closure; the work list has
no repeats and lies in the reached list; and every reached state that is no
longer waiting is closed, its successors and its parent in range being
reached. Each pop takes one state off the work list and adds as many states
to both lists as it reaches, so the number of states not reached plus the
length of the work list falls by one per pop, and the fuel of one more than
the number of states suffices.
-/

namespace ScxmlCore
namespace Chart

variable (c : Chart)

/-! ## Successors -/

theorem mem_foldr_targets {y : Nat} (l : List Nat) :
    y ∈ l.foldr (fun t acc => (c.tr t).targets ++ acc) [] ↔ ∃ t ∈ l, y ∈ (c.tr t).targets := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_append, ih]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨a, List.mem_cons_self, h⟩
      · exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    · rintro ⟨t, ht, h⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, h⟩

theorem successors_inClosure {s y : Nat} (hs : c.InClosure s) (hy : y ∈ c.successors s) :
    c.InClosure y := by
  unfold successors at hy
  simp only [List.mem_append, c.mem_foldr_targets] at hy
  rcases hy with ((⟨t, ht, hy⟩ | hy) | hy) | hy
  · exact .target hs ht hy
  · exact .written hs hy
  · split at hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact .defaultEntry hs ‹_› hy
      · exact .substituted hs ‹_› (Option.mem_toList.1 hy)
    · simp at hy
  · split at hy
    · exact .region hs ‹_› hy
    · simp at hy

theorem mem_successors_target {s t y : Nat} (ht : t ∈ (c.st s).transitions)
    (hy : y ∈ (c.tr t).targets) : y ∈ c.successors s := by
  unfold successors
  simp only [List.mem_append, c.mem_foldr_targets]
  exact Or.inl (Or.inl (Or.inl ⟨t, ht, hy⟩))

theorem mem_successors_written {s y : Nat} (hy : y ∈ c.writtenTargets s) :
    y ∈ c.successors s := by
  unfold successors
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr hy))

theorem mem_successors_initial {s y : Nat} (hc : c.isCompound s = true)
    (hy : y ∈ (c.st s).initial) : y ∈ c.successors s := by
  unfold successors
  rw [ite_eq_left hc]
  simp only [List.mem_append]
  exact Or.inl (Or.inr (Or.inl hy))

theorem mem_successors_substitution {s y : Nat} (hc : c.isCompound s = true)
    (hy : c.substitution s = some y) : y ∈ c.successors s := by
  unfold successors
  rw [ite_eq_left hc]
  simp only [List.mem_append]
  exact Or.inl (Or.inr (Or.inr (Option.mem_toList.2 hy)))

theorem mem_successors_region {s y : Nat} (hp : c.isParallel s = true)
    (hy : y ∈ c.childStates s) : y ∈ c.successors s := by
  unfold successors
  rw [ite_eq_left hp]
  simp only [List.mem_append]
  exact Or.inr hy

/-! ## Joining a state -/

theorem join_eq (acc : List Nat × List Nat) (x : Nat) :
    c.join acc x = if x < c.size ∧ x ∉ acc.1 then (ins x acc.1, x :: acc.2) else acc := by
  unfold join
  by_cases h1 : x < c.size <;> by_cases h2 : x ∈ acc.1 <;> simp [h1, h2]

theorem join_mono {acc : List Nat × List Nat} {x y : Nat} (hy : y ∈ acc.1) :
    y ∈ (c.join acc x).1 := by
  rw [c.join_eq]
  split
  · exact mem_ins.2 (Or.inr hy)
  · exact hy

theorem join_lands {acc : List Nat × List Nat} {x : Nat} (hx : x < c.size) :
    x ∈ (c.join acc x).1 := by
  rw [c.join_eq]
  split
  · exact mem_ins.2 (Or.inl rfl)
  · rename_i hc
    by_cases hm : x ∈ acc.1
    · exact hm
    · exact absurd ⟨hx, hm⟩ hc

theorem fold_mono (l : List Nat) {acc : List Nat × List Nat} {y : Nat} (hy : y ∈ acc.1) :
    y ∈ (l.foldl c.join acc).1 :=
  foldl_inv (fun acc : List Nat × List Nat => y ∈ acc.1) hy (fun _ _ _ h => c.join_mono h)

theorem fold_lands : ∀ (l : List Nat) (acc : List Nat × List Nat) {y : Nat},
    y ∈ l → y < c.size → y ∈ (l.foldl c.join acc).1
  | [], _, _, hy, _ => by simp at hy
  | x :: xs, acc, y, hy, hl => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hy with hy | hy
    · subst hy
      exact c.fold_mono xs (c.join_lands hl)
    · exact fold_lands xs _ hy hl

/-- How the two lists grow from `(r0, w0)` to `(r, w)` while states join. -/
structure Grows (r0 w0 r w : List Nat) : Prop where
  nodup : r.Nodup
  lt : ∀ x ∈ r, x < c.size
  ic : ∀ x ∈ r, c.InClosure x
  wnodup : w.Nodup
  wsub : ∀ x ∈ w, x ∈ r
  rsub : ∀ x ∈ r0, x ∈ r
  wgrow : ∀ x ∈ w0, x ∈ w
  old : ∀ x ∈ r, x ∈ r0 ∨ x ∈ w
  fresh : ∀ x ∈ w, x ∈ w0 ∨ x ∉ r0
  len : r.length + w0.length = w.length + r0.length

theorem grows_join {r0 w0 : List Nat} {acc : List Nat × List Nat} {x : Nat}
    (h : c.Grows r0 w0 acc.1 acc.2) (hx : c.InClosure x) :
    c.Grows r0 w0 (c.join acc x).1 (c.join acc x).2 := by
  rw [c.join_eq]
  split
  · rename_i hc
    obtain ⟨hlt, hnot⟩ := hc
    obtain ⟨h1, h2⟩ := ins_nodup h.nodup hnot
    have hnw : x ∉ acc.2 := fun hw => hnot (h.wsub x hw)
    refine ⟨h1, ?_, ?_, List.nodup_cons.2 ⟨hnw, h.wnodup⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases mem_ins.1 hy with hy | hy
      · subst hy
        exact hlt
      · exact h.lt y hy
    · intro y hy
      rcases mem_ins.1 hy with hy | hy
      · subst hy
        exact hx
      · exact h.ic y hy
    · intro y hy
      rcases List.mem_cons.1 hy with hy | hy
      · exact mem_ins.2 (Or.inl hy)
      · exact mem_ins.2 (Or.inr (h.wsub y hy))
    · intro y hy
      exact mem_ins.2 (Or.inr (h.rsub y hy))
    · intro y hy
      exact List.mem_cons_of_mem _ (h.wgrow y hy)
    · intro y hy
      rcases mem_ins.1 hy with hy | hy
      · exact Or.inr (List.mem_cons.2 (Or.inl hy))
      · rcases h.old y hy with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')
    · intro y hy
      rcases List.mem_cons.1 hy with hy | hy
      · subst hy
        exact Or.inr (fun h0 => hnot (h.rsub _ h0))
      · exact h.fresh y hy
    · have := h.len
      simp only [h2, List.length_cons]
      omega
  · exact h

theorem grows_fold {r0 w0 : List Nat} (l : List Nat) (hl : ∀ x ∈ l, c.InClosure x)
    (acc : List Nat × List Nat) (h : c.Grows r0 w0 acc.1 acc.2) :
    c.Grows r0 w0 (l.foldl c.join acc).1 (l.foldl c.join acc).2 :=
  foldl_inv (fun acc : List Nat × List Nat => c.Grows r0 w0 acc.1 acc.2) h
    (fun _ x hx h => c.grows_join h (hl x hx))

theorem length_le_size {r : List Nat} (hn : r.Nodup) (hl : ∀ x ∈ r, x < c.size) :
    r.length ≤ c.size := by
  have := List.Nodup.length_le_of_subset (l₂ := List.range c.size) hn
    (fun x hx => List.mem_range.2 (hl x hx))
  simpa using this

/-! ## The search -/

/-- A reached state is closed: what it adds by the clauses, and its parent,
are reached when they are in range. -/
structure Closed (r : List Nat) (x : Nat) : Prop where
  succ : ∀ y ∈ c.successors x, y < c.size → y ∈ r
  par : ∀ p, c.parent x = some p → p < c.size → p ∈ r

theorem Closed.mono {r r' : List Nat} {x : Nat} (h : c.Closed r x) (hs : ∀ y ∈ r, y ∈ r') :
    c.Closed r' x :=
  ⟨fun y hy hl => hs y (h.succ y hy hl), fun p hp hl => hs p (h.par p hp hl)⟩

/-- The invariant of the search. -/
structure SInv (r w : List Nat) : Prop where
  nodup : r.Nodup
  lt : ∀ x ∈ r, x < c.size
  ic : ∀ x ∈ r, c.InClosure x
  wnodup : w.Nodup
  wsub : ∀ x ∈ w, x ∈ r
  closed : ∀ x ∈ r, x ∉ w → c.Closed r x

/-- The two lists after one pop of `s`. -/
def popAcc (s : Nat) (r w : List Nat) : List Nat × List Nat :=
  match c.parent s with
  | some p => c.join ((c.successors s).foldl c.join (r, w)) p
  | none => (c.successors s).foldl c.join (r, w)

theorem closureAux_cons (fuel s : Nat) (r w : List Nat) :
    c.closureAux (fuel + 1) r (s :: w) =
      c.closureAux fuel (c.popAcc s r w).1 (c.popAcc s r w).2 := by
  rw [closureAux]
  unfold popAcc
  cases c.parent s <;> rfl

theorem sinv_pop {s : Nat} {r w : List Nat} (h : c.SInv r (s :: w)) :
    c.SInv (c.popAcc s r w).1 (c.popAcc s r w).2 ∧
    (c.popAcc s r w).1.length + w.length = (c.popAcc s r w).2.length + r.length ∧
    (∀ x ∈ r, x ∈ (c.popAcc s r w).1) ∧ w.length ≤ (c.popAcc s r w).2.length := by
  have hsr : s ∈ r := h.wsub s (by simp)
  have hsic : c.InClosure s := h.ic s hsr
  have hwn := List.nodup_cons.1 h.wnodup
  have base : c.Grows r w r w :=
    { nodup := h.nodup, lt := h.lt, ic := h.ic, wnodup := hwn.2,
      wsub := fun x hx => h.wsub x (List.mem_cons_of_mem _ hx),
      rsub := fun _ hx => hx, wgrow := fun _ hx => hx, old := fun _ hx => Or.inl hx,
      fresh := fun _ hx => Or.inl hx, len := Nat.add_comm _ _ }
  have g1 := c.grows_fold (c.successors s) (fun y hy => c.successors_inClosure hsic hy) (r, w) base
  have key : c.Grows r w (c.popAcc s r w).1 (c.popAcc s r w).2 ∧
      c.Closed (c.popAcc s r w).1 s := by
    unfold popAcc
    cases hp : c.parent s with
    | some p =>
      refine ⟨c.grows_join g1 (.parent hsic hp), ?_, ?_⟩
      · intro y hy hl
        exact c.join_mono (c.fold_lands _ _ hy hl)
      · intro p' hp' hl
        rw [hp] at hp'
        cases hp'
        exact c.join_lands hl
    | none =>
      refine ⟨g1, ?_, ?_⟩
      · intro y hy hl
        exact c.fold_lands _ _ hy hl
      · intro p' hp' _
        rw [hp] at hp'
        cases hp'
  obtain ⟨g, hcl⟩ := key
  refine ⟨⟨g.nodup, g.lt, g.ic, g.wnodup, g.wsub, ?_⟩, g.len, g.rsub, ?_⟩
  · intro x hx hxw
    by_cases hxs : x = s
    · subst hxs
      exact hcl
    · rcases g.old x hx with hxr | hxw'
      · have hxn : x ∉ s :: w := by
          intro hm
          rcases List.mem_cons.1 hm with hm | hm
          · exact hxs hm
          · exact hxw (g.wgrow x hm)
        exact Closed.mono c (h.closed x hxr hxn) g.rsub
      · exact absurd hxw' hxw
  · exact List.Nodup.length_le_of_subset hwn.2 (fun x hx => g.wgrow x hx)

theorem closureAux_spec : ∀ (fuel : Nat) (r w : List Nat), c.SInv r w →
    c.size - r.length + w.length < fuel →
    c.SInv (c.closureAux fuel r w) [] ∧ ∀ x ∈ r, x ∈ c.closureAux fuel r w
  | 0, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, r, [], h, _ => by
    rw [closureAux]
    exact ⟨h, fun _ hx => hx⟩
  | fuel + 1, r, s :: w, h, hf => by
    rw [c.closureAux_cons]
    obtain ⟨h1, hlen, hsub, hwl⟩ := c.sinv_pop h
    have hle := c.length_le_size h1.nodup h1.lt
    have hf' : c.size - (c.popAcc s r w).1.length + (c.popAcc s r w).2.length < fuel := by
      simp only [List.length_cons] at hf
      omega
    obtain ⟨h2, h3⟩ := closureAux_spec fuel _ _ h1 hf'
    exact ⟨h2, fun x hx => h3 x (hsub x hx)⟩

theorem closure_spec (hwf : c.WF) :
    c.SInv c.closure [] ∧ ∀ x ∈ c.initial, x ∈ c.closure := by
  have base : c.Grows [] [] [] [] :=
    { nodup := List.nodup_nil, lt := by simp, ic := by simp, wnodup := List.nodup_nil,
      wsub := by simp, rsub := by simp, wgrow := by simp, old := by simp, fresh := by simp,
      len := rfl }
  have g := c.grows_fold c.initial (fun _ hx => .initial hx) ([], []) base
  have hs : c.SInv (c.initial.foldl c.join ([], [])).1 (c.initial.foldl c.join ([], [])).2 :=
    ⟨g.nodup, g.lt, g.ic, g.wnodup, g.wsub, fun x hx hxw => by
      rcases g.old x hx with h | h
      · simp at h
      · exact absurd h hxw⟩
  have hle := c.length_le_size g.nodup g.lt
  have hlen := g.len
  simp only [List.length_nil, Nat.add_zero] at hlen
  have hf : c.size - (c.initial.foldl c.join ([], [])).1.length +
      (c.initial.foldl c.join ([], [])).2.length < c.size + 1 := by
    omega
  obtain ⟨h1, h2⟩ := c.closureAux_spec _ _ _ hs hf
  exact ⟨h1, fun x hx => h2 x (c.fold_lands _ _ hx (c.initial_lt hwf hx))⟩

/-- On a well-formed chart the validator's search returns exactly the states
of the six-clause closure. -/
theorem mem_closure_iff (hwf : c.WF) {s : Nat} : s ∈ c.closure ↔ c.InClosure s := by
  obtain ⟨hS, hinit⟩ := c.closure_spec hwf
  have hcl : ∀ y ∈ c.closure, c.Closed c.closure y := fun y hy => hS.closed y hy (by simp)
  have hlt : ∀ {x}, c.InClosure x → x < c.size := fun h => InClosure.lt_size c hwf h
  constructor
  · exact hS.ic s
  · intro h
    induction h with
    | @initial s hs => exact hinit s hs
    | @target s t x hs ht hx ih =>
      exact (hcl s ih).succ x (c.mem_successors_target ht hx) (hlt (.target hs ht hx))
    | @defaultEntry s x hs hc hx ih =>
      exact (hcl s ih).succ x (c.mem_successors_initial hc hx) (hlt (.defaultEntry hs hc hx))
    | @region s x hs hp hx ih =>
      exact (hcl s ih).succ x (c.mem_successors_region hp hx) (hlt (.region hs hp hx))
    | @parent s p hs hp ih =>
      exact (hcl s ih).par p hp (hlt (.parent hs hp))
    | @written h x hh hx ih =>
      exact (hcl h ih).succ x (c.mem_successors_written hx) (hlt (.written hh hx))
    | @substituted s x hs hc hx ih =>
      exact (hcl s ih).succ x (c.mem_successors_substitution hc hx)
        (hlt (.substituted hs hc hx))

end Chart
end ScxmlCore
