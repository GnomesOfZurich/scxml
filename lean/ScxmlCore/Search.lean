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
  induction l <;> simp_all

theorem successors_inClosure {s y : Nat} (hs : c.InClosure s) (hy : y ∈ c.successors s) :
    c.InClosure y := by
  simp only [successors, List.mem_append, c.mem_foldr_targets] at hy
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
  simp only [successors, List.mem_append, c.mem_foldr_targets]
  exact Or.inl (Or.inl (Or.inl ⟨t, ht, hy⟩))

theorem mem_successors_written {s y : Nat} (hy : y ∈ c.writtenTargets s) :
    y ∈ c.successors s := by
  simp [successors, hy]

theorem mem_successors_initial {s y : Nat} (hc : c.isCompound s = true)
    (hy : y ∈ (c.st s).initial) : y ∈ c.successors s := by
  simp [successors, hc, hy]

theorem mem_successors_substitution {s y : Nat} (hc : c.isCompound s = true)
    (hy : c.substitution s = some y) : y ∈ c.successors s := by
  simp [successors, hc, hy]

theorem mem_successors_region {s y : Nat} (hp : c.isParallel s = true)
    (hy : y ∈ c.childStates s) : y ∈ c.successors s := by
  simp [successors, hp, hy]

/-! ## Joining a state -/

theorem join_eq (acc : List Nat × List Nat) (x : Nat) :
    c.join acc x = if x < c.size ∧ x ∉ acc.1 then (ins x acc.1, x :: acc.2) else acc := by
  simp [join]

theorem join_mono {acc : List Nat × List Nat} {x y : Nat} (hy : y ∈ acc.1) :
    y ∈ (c.join acc x).1 := by
  rw [c.join_eq]; split <;> simp [mem_ins, hy]

theorem join_lands {acc : List Nat × List Nat} {x : Nat} (hx : x < c.size) :
    x ∈ (c.join acc x).1 := by
  rw [c.join_eq]; split <;> simp_all [mem_ins]

theorem fold_mono (l : List Nat) {acc : List Nat × List Nat} {y : Nat} (hy : y ∈ acc.1) :
    y ∈ (l.foldl c.join acc).1 :=
  foldl_inv (fun acc : List Nat × List Nat => y ∈ acc.1) hy (fun _ _ _ h => c.join_mono h)

theorem fold_lands (l : List Nat) (acc : List Nat × List Nat) {y : Nat}
    (hy : y ∈ l) (hl : y < c.size) : y ∈ (l.foldl c.join acc).1 := by
  induction l generalizing acc with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact c.fold_mono xs (c.join_lands hl)
    · exact ih _ hy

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
    have h2 := ins_nodup h.nodup hc.2
    have := h.len
    have := h.wsub
    have := h.lt; have := h.ic; have := h.wnodup; have := h.rsub; have := h.wgrow
    have := h.old; have := h.fresh
    refine ⟨h2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [mem_ins, List.mem_cons, List.nodup_cons, List.length_cons, h2.2] <;>
      grind
  · exact h

theorem grows_fold {r0 w0 : List Nat} (l : List Nat) (hl : ∀ x ∈ l, c.InClosure x)
    (acc : List Nat × List Nat) (h : c.Grows r0 w0 acc.1 acc.2) :
    c.Grows r0 w0 (l.foldl c.join acc).1 (l.foldl c.join acc).2 :=
  foldl_inv (fun acc : List Nat × List Nat => c.Grows r0 w0 acc.1 acc.2) h
    (fun _ x hx h => c.grows_join h (hl x hx))

theorem length_le_size {r : List Nat} (hn : r.Nodup) (hl : ∀ x ∈ r, x < c.size) :
    r.length ≤ c.size := by
  simpa using hn.length_le_of_subset (l₂ := List.range c.size)
    (fun x hx => List.mem_range.2 (hl x hx))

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
  rw [closureAux, popAcc]
  cases c.parent s <;> rfl

theorem sinv_pop {s : Nat} {r w : List Nat} (h : c.SInv r (s :: w)) :
    c.SInv (c.popAcc s r w).1 (c.popAcc s r w).2 ∧
    (c.popAcc s r w).1.length + w.length = (c.popAcc s r w).2.length + r.length ∧
    (∀ x ∈ r, x ∈ (c.popAcc s r w).1) ∧ w.length ≤ (c.popAcc s r w).2.length := by
  have hsic : c.InClosure s := h.ic s (h.wsub s (by simp))
  have hwn := List.nodup_cons.1 h.wnodup
  have g1 := c.grows_fold (c.successors s) (fun y hy => c.successors_inClosure hsic hy) (r, w)
    ⟨h.nodup, h.lt, h.ic, hwn.2, fun x hx => h.wsub x (List.mem_cons_of_mem _ hx),
      fun _ hx => hx, fun _ hx => hx, fun _ hx => Or.inl hx, fun _ hx => Or.inl hx,
      Nat.add_comm _ _⟩
  obtain ⟨g, hcl⟩ : c.Grows r w (c.popAcc s r w).1 (c.popAcc s r w).2 ∧
      c.Closed (c.popAcc s r w).1 s := by
    unfold popAcc
    cases hp : c.parent s with
    | some p =>
      exact ⟨c.grows_join g1 (.parent hsic hp),
        fun y hy hl => c.join_mono (c.fold_lands _ _ hy hl),
        fun p' hp' hl => by cases hp.symm.trans hp'; exact c.join_lands hl⟩
    | none => exact ⟨g1, fun y hy hl => c.fold_lands _ _ hy hl, by simp [hp]⟩
  refine ⟨⟨g.nodup, g.lt, g.ic, g.wnodup, g.wsub, fun x hx hxw => ?_⟩, g.len, g.rsub,
    hwn.2.length_le_of_subset g.wgrow⟩
  by_cases hxs : x = s
  · exact hxs ▸ hcl
  · rcases g.old x hx with hxr | hxw'
    · exact (h.closed x hxr (by simp [hxs, mt (g.wgrow x) hxw])).mono c g.rsub
    · exact absurd hxw' hxw

theorem closureAux_spec (fuel : Nat) (r w : List Nat) (h : c.SInv r w)
    (hf : c.size - r.length + w.length < fuel) :
    c.SInv (c.closureAux fuel r w) [] ∧ ∀ x ∈ r, x ∈ c.closureAux fuel r w := by
  induction fuel generalizing r w with
  | zero => omega
  | succ fuel ih =>
    cases w with
    | nil => rw [closureAux]; exact ⟨h, fun _ hx => hx⟩
    | cons s w =>
      rw [c.closureAux_cons]
      obtain ⟨h1, hlen, hsub, hwl⟩ := c.sinv_pop h
      have := c.length_le_size h1.nodup h1.lt
      obtain ⟨h2, h3⟩ := ih _ _ h1 (by simp only [List.length_cons] at hf; omega)
      exact ⟨h2, fun x hx => h3 x (hsub x hx)⟩

theorem closure_spec (hwf : c.WF) :
    c.SInv c.closure [] ∧ ∀ x ∈ c.initial, x ∈ c.closure := by
  have g := c.grows_fold c.initial (fun _ hx => .initial hx) ([], [])
    (r0 := []) (w0 := []) (by constructor <;> simp)
  have := c.length_le_size g.nodup g.lt
  have hlen := g.len
  simp only [List.length_nil, Nat.add_zero] at hlen
  obtain ⟨h1, h2⟩ := c.closureAux_spec (c.size + 1) _ _
    ⟨g.nodup, g.lt, g.ic, g.wnodup, g.wsub, fun x hx hxw => by simpa [hxw] using g.old x hx⟩
    (by omega)
  exact ⟨h1, fun x hx => h2 x (c.fold_lands _ _ hx (c.initial_lt hwf hx))⟩

/-- On a well-formed chart the validator's search returns exactly the states
of the six-clause closure. -/
theorem mem_closure_iff (hwf : c.WF) {s : Nat} : s ∈ c.closure ↔ c.InClosure s := by
  obtain ⟨hS, hinit⟩ := c.closure_spec hwf
  have hcl : ∀ y ∈ c.closure, c.Closed c.closure y := fun y hy => hS.closed y hy (by simp)
  have hlt : ∀ {x}, c.InClosure x → x < c.size := fun h => h.lt_size c hwf
  refine ⟨hS.ic s, fun h => ?_⟩
  induction h with
  | initial hs => exact hinit _ hs
  | target hs ht hx ih =>
    exact (hcl _ ih).succ _ (c.mem_successors_target ht hx) (hlt (.target hs ht hx))
  | defaultEntry hs hc hx ih =>
    exact (hcl _ ih).succ _ (c.mem_successors_initial hc hx) (hlt (.defaultEntry hs hc hx))
  | region hs hp hx ih =>
    exact (hcl _ ih).succ _ (c.mem_successors_region hp hx) (hlt (.region hs hp hx))
  | parent hs hp ih => exact (hcl _ ih).par _ hp (hlt (.parent hs hp))
  | written hh hx ih =>
    exact (hcl _ ih).succ _ (c.mem_successors_written hx) (hlt (.written hh hx))
  | substituted hs hc hx ih =>
    exact (hcl _ ih).succ _ (c.mem_successors_substitution hc hx) (hlt (.substituted hs hc hx))

end Chart
end ScxmlCore
