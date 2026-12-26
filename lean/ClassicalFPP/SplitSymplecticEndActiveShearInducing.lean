import ClassicalFPP.SplitSymplecticEndActiveShearTangent
import ClassicalFPP.SplitSymplecticEndParabolicOrbitDifferential
import ClassicalFPP.SplitSymplecticEndNormalization

/-! Comparison of the original normalized inducing differential with the
complex parabolic Lie action. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

theorem realEndOriginalNormalizedInducing_hasDerivAt_complexTangent
    (m : ℕ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (σ : LieAlgebra.Symplectic.sp
      {j : Fin (m + 1) // j ≠ (0 : Fin (m + 1))} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (x : ℂ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (v : H)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (p₀ : p 0 = 1)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0)
    (hd : HasDerivAt
      (fun t : ℝ ↦ ρ (realLeviLowerGroupHom m (p t)) v)
      (σ (endResidualLieHom 0
        (activeShearCurveTangent m p Y p₀ hY)) v) 0) :
    HasDerivAt
      (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x (p t) v)
      (endNormalizedInducingAction 0 σ x
        (activeShearCurveTangent m p Y p₀ hY) v) 0 := by
  have h := realEndOriginalNormalizedInducing_hasDerivAt_of_matrix
    m ρ x p v
    (σ (endResidualLieHom 0 (activeShearCurveTangent m p Y p₀ hY)) v)
    Y p₀ hY hd
  convert h using 1
  rw [endNormalizedInducingAction_apply,
    activeShearCurveTangent_character]
  simp [RCLike.algebraMap_eq_ofReal, mul_comm, add_comm]

end ClassicalFPP.SplitSymplecticEnd
