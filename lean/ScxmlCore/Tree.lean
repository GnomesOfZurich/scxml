import ScxmlCore.WellFormed

/-!
# The tree in pre-order

A chart holds its states in document order, a depth-first pre-order walk.
`Chart.PreOrder` states what that order gives: the subtree of a state, the
state and its descendants, is an interval of positions that starts at the
state. `Chart.preOrder_iff` proves it equivalent to the rule `Chart.WF`
checks state by state, that the state before each state is its parent or a
descendant of its parent, given that every parent comes before its child;
so every well-formed chart is in pre-order (`Chart.WF.preOrder`).

The facts about ancestors here hold of every chart: `Chart.ancestors`
follows a parent only to a smaller position, so the proper ancestors of a
state are a chain that falls in position, any two of them are one an
ancestor of the other, and a property closed under parents holds of every
ancestor (`Chart.mem_ancestors_induction`).
-/

namespace ScxmlCore
namespace Chart

variable (c : Chart)

/-! ## Ancestors -/

theorem ancestors_of_parent {s p : Nat} (hp : c.parent s = some p) (hlt : p < s) :
    c.ancestors s = p :: c.ancestors p := by
  rw [ancestors]; simp [hp, hlt]

theorem ancestors_of_not_parent {s : Nat} (h : ∀ p, c.parent s = some p → ¬p < s) :
    c.ancestors s = [] := by
  rw [ancestors]; split <;> simp_all

/-- The first proper ancestor is the parent, and it comes before. -/
theorem mem_ancestors_iff {s a : Nat} :
    a ∈ c.ancestors s ↔ ∃ p, c.parent s = some p ∧ p < s ∧ (a = p ∨ a ∈ c.ancestors p) := by
  rw [ancestors]; split <;> (try split) <;> simp_all <;> omega

/-- A property that holds of `s` and passes from a state to its parent,
which comes before it, holds of every proper ancestor of `s`. -/
theorem mem_ancestors_induction (P : Nat → Prop) {s a : Nat} (hs : P s)
    (step : ∀ x p, P x → c.parent x = some p → p < x → P p) (ha : a ∈ c.ancestors s) :
    P a := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    obtain ⟨p, hp, hlt, rfl | ha⟩ := c.mem_ancestors_iff.1 ha
    · exact step _ _ hs hp hlt
    · exact ih p hlt (step _ _ hs hp hlt) ha

theorem lt_of_mem_ancestors {s a : Nat} (h : a ∈ c.ancestors s) : a < s := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    obtain ⟨p, _, hlt, rfl | ha⟩ := c.mem_ancestors_iff.1 h
    · exact hlt
    · exact Nat.lt_trans (ih p hlt ha) hlt

theorem lt_of_isDescendant {x s : Nat} (h : c.isDescendant x s = true) : s < x :=
  c.lt_of_mem_ancestors (List.contains_iff_mem.1 h)

theorem isDescendant_iff {x s : Nat} : c.isDescendant x s = true ↔ s ∈ c.ancestors x := by
  simp [isDescendant]

/-- The proper ancestors fall in position, nearest first. -/
theorem ancestors_pairwise (s : Nat) : (c.ancestors s).Pairwise (· > ·) := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    by_cases h : ∃ p, c.parent s = some p ∧ p < s
    · obtain ⟨p, hp, hlt⟩ := h
      rw [c.ancestors_of_parent hp hlt]
      exact List.pairwise_cons.2 ⟨fun a ha => c.lt_of_mem_ancestors ha, ih p hlt⟩
    · rw [c.ancestors_of_not_parent (fun p hp hlt => h ⟨p, hp, hlt⟩)]
      exact List.Pairwise.nil

/-- An ancestor of an ancestor is an ancestor. -/
theorem ancestors_subset {s a : Nat} (h : a ∈ c.ancestors s) :
    ∀ b ∈ c.ancestors a, b ∈ c.ancestors s :=
  c.mem_ancestors_induction (fun a => ∀ b ∈ c.ancestors a, b ∈ c.ancestors s)
    (fun _ hb => hb)
    (fun x p hx hp hlt b hb => hx b (by simp [c.ancestors_of_parent hp hlt, hb])) h

theorem isDescendant_trans {x y s : Nat} (hxy : c.isDescendant x y = true)
    (hys : c.isDescendant y s = true) : c.isDescendant x s = true :=
  c.isDescendant_iff.2 (c.ancestors_subset (c.isDescendant_iff.1 hxy) s (c.isDescendant_iff.1 hys))

/-- Two proper ancestors of one state are one an ancestor of the other. -/
theorem ancestors_comparable {s a b : Nat} (ha : a ∈ c.ancestors s) (hb : b ∈ c.ancestors s) :
    a = b ∨ a ∈ c.ancestors b ∨ b ∈ c.ancestors a := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    obtain ⟨p, hp, hlt, rfl | ha⟩ := c.mem_ancestors_iff.1 ha <;>
      obtain ⟨q, hq, -, rfl | hb⟩ := c.mem_ancestors_iff.1 hb <;> simp_all
    exact ih _ hlt ha hb

/-- A state with a parent is a position of the chart. -/
theorem lt_size_of_parent {s p : Nat} (h : c.parent s = some p) : s < c.size := by
  unfold parent st Array.getD at h
  split at h
  · assumption
  · exact absurd h (by revert p; decide)

theorem lt_size_of_isDescendant {x s : Nat} (h : c.isDescendant x s = true) : x < c.size := by
  obtain ⟨p, hp, -⟩ := c.mem_ancestors_iff.1 (c.isDescendant_iff.1 h)
  exact c.lt_size_of_parent hp

/-! ## Pre-order -/

/-- The chart is in pre-order: the subtree of each state `s`, `s` and its
descendants, is an interval of positions. Descendants come after `s`
(`Chart.lt_of_isDescendant`), so the interval starts at `s`, and every
position between `s` and a descendant is a descendant too. -/
def PreOrder : Prop :=
  ∀ s x y, c.isDescendant x s = true → s < y → y < x → c.isDescendant y s = true

/-- The rule `Chart.treeOk` checks of each state with a parent `p`, that the
state before it is `p` or a descendant of `p`, gives the chart in pre-order,
and the converse holds where every parent comes before its child. -/
theorem preOrder_iff (hpar : ∀ s p, c.parent s = some p → p < s) :
    (∀ s, s < c.size → ∀ p, c.parent s = some p → s - 1 = p ∨ c.isDescendant (s - 1) p = true) ↔
      c.PreOrder := by
  constructor
  · intro hrule s x y hx hsy hyx
    obtain ⟨k, rfl⟩ : ∃ k, x = y + k := ⟨x - y, by omega⟩
    clear hyx
    induction k generalizing y with
    | zero => exact hx
    | succ k ih =>
      have hd := ih (y + 1) (by omega) (by rwa [Nat.add_right_comm, Nat.add_assoc])
      obtain ⟨p, hp, -, hsp⟩ := c.mem_ancestors_iff.1 (c.isDescendant_iff.1 hd)
      rcases hrule (y + 1) (c.lt_size_of_parent hp) p hp with h | h <;>
        simp only [Nat.add_sub_cancel] at h
      · subst h
        rcases hsp with rfl | hsp
        · omega
        · exact c.isDescendant_iff.2 hsp
      · rcases hsp with rfl | hsp
        · exact h
        · exact c.isDescendant_trans h (c.isDescendant_iff.2 hsp)
  · intro hpre s _ p hp
    have hps := hpar s p hp
    by_cases h : s - 1 = p
    · exact Or.inl h
    · exact Or.inr (hpre p s (s - 1)
        (c.isDescendant_iff.2 (by simp [c.ancestors_of_parent hp hps])) (by omega) (by omega))

/-- Every well-formed chart is in pre-order. -/
theorem WF.preOrder {c : Chart} (hwf : c.WF) : c.PreOrder := by
  have hrule : ∀ s, s < c.size → ∀ p, c.parent s = some p →
      p < s ∧ (s - 1 = p ∨ c.isDescendant (s - 1) p = true) := by
    intro s hs p hp
    have h := (hwf.2.1 s hs).1
    simp only [treeOk, show (c.st s).parent = some p from hp, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.2⟩
  exact (c.preOrder_iff fun s p hp => (hrule s (c.lt_size_of_parent hp) p hp).1).1
    fun s hs p hp => (hrule s hs p hp).2

end Chart
end ScxmlCore
