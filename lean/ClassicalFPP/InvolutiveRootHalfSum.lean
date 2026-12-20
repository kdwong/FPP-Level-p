import ClassicalFPP.InvolutiveRootChoice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs

/-! The finite partition and half-sum identity for involutive root pairs. -/

noncomputable section
open scoped BigOperators Classical

namespace ClassicalFPP

variable {α : Type*} [Fintype α]

/-- The members of an invariant finite set that are not fixed by its involution. -/
def involutiveNonfixed (σ : Equiv.Perm α) (S : Set α) : Finset α :=
  by classical exact Finset.univ.filter (fun x => x ∈ S ∧ σ x ≠ x)

variable [LinearOrder α]

theorem involutivePairChoice_union_image (σ : Equiv.Perm α) (S : Set α)
    (hσ : Function.Involutive σ) (hS : ∀ x, x ∈ S ↔ σ x ∈ S) :
    involutivePairChoice σ S ∪ (involutivePairChoice σ S).image σ =
      involutiveNonfixed σ S := by
  classical
  ext x
  simp only [Finset.mem_union, Finset.mem_image,
    involutivePairChoice_mem, involutiveNonfixed, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hxS, hlt⟩ | ⟨y, ⟨hyS, hylt⟩, rfl⟩)
    · exact ⟨hxS, (ne_of_lt hlt).symm⟩
    · refine ⟨(hS y).mp hyS, ?_⟩
      simpa only [hσ y] using (ne_of_lt hylt)
  · rintro ⟨hxS, hne⟩
    rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
    · exact Or.inl ⟨hxS, hlt⟩
    · refine Or.inr ⟨σ x, ⟨(hS x).mp hxS, ?_⟩, hσ x⟩
      rwa [hσ x]

theorem involutivePairChoice_disjoint_image (σ : Equiv.Perm α) (S : Set α)
    (hσ : Function.Involutive σ) :
    Disjoint (involutivePairChoice σ S)
      ((involutivePairChoice σ S).image σ) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hxi
  obtain ⟨_, hlt⟩ := (involutivePairChoice_mem σ S x).mp hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxi
  obtain ⟨_, hylt⟩ := (involutivePairChoice_mem σ S y).mp hy
  rw [hσ y] at hlt
  exact (not_lt_of_ge hylt.le) hlt

/-- If paired roots have equal compact weights, the sum of the weights
of one root from each pair is half the sum over all nonfixed roots. -/
theorem involutivePairChoice_half_sum (σ : Equiv.Perm α) (S : Set α)
    (hσ : Function.Involutive σ) (hS : ∀ x, x ∈ S ↔ σ x ∈ S)
    {R : Type*} [CommSemiring R] (w : α → R) (hw : ∀ x, w (σ x) = w x) :
    (2 : R) * ∑ x ∈ involutivePairChoice σ S, w x =
      ∑ x ∈ involutiveNonfixed σ S, w x := by
  classical
  have hdis := involutivePairChoice_disjoint_image σ S hσ
  have hpart := involutivePairChoice_union_image σ S hσ hS
  rw [← hpart, Finset.sum_union hdis]
  have himage :
      ∑ x ∈ (involutivePairChoice σ S).image σ, w x =
        ∑ x ∈ involutivePairChoice σ S, w x := by
    rw [Finset.sum_image]
    · simp only [hw]
    · intro a _ b _ hab
      exact σ.injective hab
  rw [himage]
  rw [two_mul]

end ClassicalFPP
