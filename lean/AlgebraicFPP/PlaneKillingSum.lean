import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKillingLengths

/-! The Killing form on all block coordinates simultaneously. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairedLines
variable {J g : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
  {D : Matrix J J ℂ} (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra D)
local notation "κ" => killingForm ℂ g



variable {r : ℕ} {T : Type} [Fintype T] (R : PairedLines (Fin r × T) J)
    {c : J → ℂ} (hd : D = diagonal c)
    (hu : ∀ i j, c (R.u i) = c (R.u j)) (hv : ∀ i j, c (R.v i) = c (R.v j))
    (X : Fin r × T → g) (hx : ∀ i, (φ (X i)).val = R.axis i)

include hd hu hv hx in
theorem killing_blocks :
    (∀ i j : Fin r, i ≠ j → κ (∑ a, X (i,a)) (∑ b, X (j,b)) = 0) ∧
    ∃ z : ℂ, ∀ i : Fin r, κ (∑ a, X (i,a)) (∑ b, X (i,b)) = z := by
  have he (i j : Fin r) (a : T) :
      κ (X (i,a)) (∑ b, X (j,b)) = if i = j then κ (X (i,a)) (X (i,a)) else 0 := by
    rw [map_sum]
    by_cases e : i = j
    · subst j
      rw [if_pos rfl,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      exact fun b _ h ↦ R.vanish φ hd X hx _ _ (by simp [Ne.symm h])
    rw [if_neg e]
    exact Finset.sum_eq_zero fun b _ ↦ R.vanish φ hd X hx _ _ (by simp [e])
  constructor
  · intro i j h
    rw [map_sum (killingForm ℂ g),LinearMap.sum_apply]
    simp only [he,if_neg h,Finset.sum_const_zero]
  rcases isEmpty_or_nonempty (Fin r) with h|h
  · exact ⟨0,fun i ↦ isEmptyElim i⟩
  obtain ⟨j⟩ := h
  refine ⟨∑ a, κ (X (j,a)) (X (j,a)),fun i ↦ ?_⟩
  rw [map_sum (killingForm ℂ g),LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ (he i i a).trans
    ((if_pos rfl).trans (R.lengths φ hd hu hv X hx _ _))

#print axioms killing_blocks
end PairedLines
end ClassicalFPP.OrdinaryGrading
