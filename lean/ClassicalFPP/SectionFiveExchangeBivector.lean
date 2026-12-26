import ClassicalFPP.SectionFiveExchangeCrossCasimir

/-! The invariant symplectic tensor for the weight-zero exchange. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
open SplitSymplecticEnd (linearPolynomial definingDerivation)

local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ
local notation "Mat" => exchangeMatrix (Fin 2)
local notation "e" => TensorProduct.piScalarRight ℂ ℂ P ExchangeIndex

def exchangeMatrixTensor : Mat →ₗ[ℂ] P ⊗[ℂ] V where
  toFun A := (e).symm fun i ↦ linearPolynomial (A *ᵥ Pi.single i 1)
  map_add' A B := by
    apply (e).injective
    rw [map_add]
    simp only [LinearEquiv.apply_symm_apply]
    funext i
    simp only [Pi.add_apply, Matrix.add_mulVec, map_add]
  map_smul' c A := by
    apply (e).injective
    rw [map_smul]
    simp only [LinearEquiv.apply_symm_apply]
    funext i
    simp only [Pi.smul_apply, Matrix.smul_mulVec, map_smul, RingHom.id_apply]

@[simp] theorem exchangeMatrixTensor_coordinate (A : Mat) (i : ExchangeIndex) :
    exchangeCoordinate i (exchangeMatrixTensor A) = linearPolynomial (A *ᵥ Pi.single i 1) := by
  change ((e) ((e).symm fun j ↦ linearPolynomial (A *ᵥ Pi.single j 1))) i = _
  rw [LinearEquiv.apply_symm_apply]

theorem exchangeCoordinate_lie (M : Mat) (t : P ⊗[ℂ] V) (i : ExchangeIndex) :
    exchangeCoordinate i ⁅M, t⁆ = definingDerivation M (exchangeCoordinate i t) +
      ∑ j, M i j • exchangeCoordinate j t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [lie_add, map_add, hx, hy, smul_add, Finset.sum_add_distrib]; abel
  | tmul p v =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add]
    simp only [exchangeCoordinate_tmul]
    change v i • definingDerivation M p + (M *ᵥ v) i • p =
      definingDerivation M (v i • p) + ∑ j, M i j • (v j • p)
    rw [Derivation.map_smul]
    simp [Matrix.mulVec, dotProduct, smul_smul, add_smul]

theorem exchangeMatrixTensor_lie (M A : Mat) :
    ⁅M, exchangeMatrixTensor A⁆ = exchangeMatrixTensor (M * A + A * M.transpose) := by
  apply (e).injective
  funext i
  change exchangeCoordinate i ⁅M, exchangeMatrixTensor A⁆ =
    exchangeCoordinate i (exchangeMatrixTensor (M * A + A * M.transpose))
  rw [exchangeCoordinate_lie, exchangeMatrixTensor_coordinate,
    SplitSymplecticEnd.definingDerivation_linear, Matrix.mulVec_mulVec,
    exchangeMatrixTensor_coordinate, Matrix.add_mulVec, map_add]
  congr 1
  simp only [exchangeMatrixTensor_coordinate]
  have hv : M.transpose *ᵥ Pi.single i 1 = ∑ j, M i j • Pi.single j 1 := by
    ext k
    simp [Matrix.mulVec_single, Pi.single_apply]
  rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_sum, map_sum]
  simp only [Matrix.mulVec_smul, map_smul]

theorem exchangeSymplectic_inverse_form (M : exchangeLie) :
    M.val * Matrix.J (Fin 2) ℂ + Matrix.J (Fin 2) ℂ * M.val.transpose = 0 := by
  have hs := (mem_skewAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) M.val).mp M.property
  change M.val.transpose * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * (-M.val) at hs
  rw [Matrix.mul_neg] at hs
  have ht := congrArg (fun A : Mat ↦ A * Matrix.J (Fin 2) ℂ) hs
  simp only [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul] at ht
  have ht' : M.val.transpose = Matrix.J (Fin 2) ℂ * (M.val * Matrix.J (Fin 2) ℂ) := neg_injective ht
  rw [ht', ← Matrix.mul_assoc (Matrix.J (Fin 2) ℂ) (Matrix.J (Fin 2) ℂ),
    Matrix.J_squared, Matrix.neg_mul, Matrix.one_mul, add_neg_cancel]

def exchangeInvariantTensor : P ⊗[ℂ] V := exchangeMatrixTensor (-Matrix.J (Fin 2) ℂ)

theorem exchangeInvariantTensor_lie (M : exchangeLie) : ⁅M, exchangeInvariantTensor⁆ = 0 := by
  change ⁅M.val, exchangeMatrixTensor (-Matrix.J (Fin 2) ℂ)⁆ = 0
  rw [exchangeMatrixTensor_lie]
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, exchangeSymplectic_inverse_form, neg_zero, map_zero]

end ClassicalFPP.SectionFive
