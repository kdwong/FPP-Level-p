import SharedGK.Modules.Basic

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace CartanPair
variable {g h : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  (e : g ≃ₗ⁅ℝ⁆ h)

local notation "E" => complexificationLieEquiv e

/-- The involution transported along a real isomorphism. -/
def conjugateTheta (θ : h ≃ₗ⁅ℝ⁆ h) : g ≃ₗ⁅ℝ⁆ g := (e.trans θ).trans e.symm

theorem conjugateTheta_apply (θ : h ≃ₗ⁅ℝ⁆ h) (x : g) :
    e (conjugateTheta e θ x) = θ (e x) := e.apply_symm_apply _

theorem conjugateTheta_cartan (θ : h ≃ₗ⁅ℝ⁆ h) (hθ : IsCartanInvolution θ) :
    IsCartanInvolution (conjugateTheta e θ) := by
  constructor
  · intro x
    apply (show Function.Injective e from e.injective)
    rw [conjugateTheta_apply, conjugateTheta_apply, hθ.1 _]
  · intro x hx
    change 0 < -killingForm ℝ g x (conjugateTheta e θ x)
    rw [← killingForm_of_equiv_apply e, conjugateTheta_apply]
    exact hθ.2 _ ((map_ne_zero_iff e e.injective).mpr hx)

theorem conjugateTheta_fixed (θ : h ≃ₗ⁅ℝ⁆ h) (x : g) :
    x ∈ fixedLieSubalgebra (conjugateTheta e θ) ↔ e x ∈ fixedLieSubalgebra θ := by
  rw [mem_fixedLieSubalgebra, mem_fixedLieSubalgebra, ← (show Function.Injective e from e.injective).eq_iff,
    conjugateTheta_apply]

theorem conjugateTheta_complex (θ : h ≃ₗ⁅ℝ⁆ h) (x : ℂ ⊗[ℝ] g) :
    E (complexificationLieEquiv (conjugateTheta e θ) x) =
      complexificationLieEquiv θ (E x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp only [complexificationLieEquiv_tmul, conjugateTheta_apply]
  | add _ _ hx hy => simp only [map_add, hx, hy]

theorem conjugateTheta_k (θ : h ≃ₗ⁅ℝ⁆ h) (x : ℂ ⊗[ℝ] g) :
    x ∈ complexifiedLieSubalgebra (fixedLieSubalgebra (conjugateTheta e θ)) ↔
      E x ∈ complexifiedLieSubalgebra (fixedLieSubalgebra θ) := by
  rw [mem_complexifiedLieSubalgebra_iff, mem_complexifiedLieSubalgebra_iff]
  change _ ↔ complexificationPart Complex.reLm (e.toLinearEquiv.toLinearMap.baseChange ℂ x) ∈
    fixedLieSubalgebra θ ∧ complexificationPart Complex.imLm
      (e.toLinearEquiv.toLinearMap.baseChange ℂ x) ∈ fixedLieSubalgebra θ
  rw [complexificationPart_baseChange, complexificationPart_baseChange,
    conjugateTheta_fixed, conjugateTheta_fixed]
  rfl

end CartanPair
end ClassicalFPP
