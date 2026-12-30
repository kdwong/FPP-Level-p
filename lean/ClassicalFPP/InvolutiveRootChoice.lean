import SharedGK.Modules.Basic
import Mathlib.Data.Finset.Sort

/-! A finite selection of one element from each nonfixed orbit of an
involution, restricted to an invariant set. -/

namespace ClassicalFPP

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- In a finite linearly ordered set, choose the lesser member of each
two-element orbit of an involution, subject to an invariant predicate. -/
noncomputable def involutivePairChoice (σ : Equiv.Perm α) (S : Set α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => x ∈ S ∧ x < σ x)

theorem involutivePairChoice_mem (σ : Equiv.Perm α) (S : Set α) (x : α) :
    x ∈ involutivePairChoice σ S ↔ x ∈ S ∧ x < σ x := by
  classical
  simp [involutivePairChoice]

/-- For every nonfixed element of an invariant set, exactly one member
of its two-element orbit is selected. -/
theorem involutivePairChoice_exact (σ : Equiv.Perm α) (S : Set α)
    (hσ : Function.Involutive σ)
    (hS : ∀ x, x ∈ S ↔ σ x ∈ S)
    (x : α) (hx : x ∈ S) (hne : σ x ≠ x) :
    x ∈ involutivePairChoice σ S ↔ σ x ∉ involutivePairChoice σ S := by
  rw [involutivePairChoice_mem, involutivePairChoice_mem]
  constructor
  · rintro ⟨_, hlt⟩ ⟨_, hlt'⟩
    rw [hσ x] at hlt'
    exact (not_lt_of_ge hlt.le) hlt'
  · intro hnot
    refine ⟨hx, ?_⟩
    rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
    · exact hlt
    · exfalso
      apply hnot
      refine ⟨(hS x).mp hx, ?_⟩
      rwa [hσ x]

end ClassicalFPP
