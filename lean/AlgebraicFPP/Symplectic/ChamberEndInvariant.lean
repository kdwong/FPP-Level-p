import AlgebraicFPP.Symplectic.ChamberEndBracket

/-! The invariant symplectic tensor of the defining factor. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ}

abbrev endPositiveTensorMatrix (m : ℕ) : ((endPositiveDefining m) ⊗[ℂ] (endPositiveDefining m)) ≃ₗ[ℂ]
    Matrix (endPositiveIndex m) (endPositiveIndex m) ℂ :=
  (TensorProduct.piScalarRight ℂ ℂ (endPositiveDefining m) (endPositiveIndex m)).trans
    (Matrix.transposeLinearEquiv (endPositiveIndex m) (endPositiveIndex m) ℂ ℂ)

theorem hEndPositiveTensorMatrix_tmul (v u : (endPositiveDefining m)) :
    (endPositiveTensorMatrix m) (v ⊗ₜ[ℂ] u) = Matrix.vecMulVec v u := by
  ext a b
  change u b • v a = v a * u b
  exact mul_comm _ _

abbrev endPositiveSymplecticTensor (m : ℕ) := (endPositiveTensorMatrix m).symm (-Matrix.J (Fin (1 + m)) ℂ)

abbrev endPositiveBasisTensor (m : ℕ) (k : Fin (1 + m)) :
    (endPositiveDefining m) ⊗[ℂ] (endPositiveDefining m) :=
  (Pi.single (.inl k) 1 ⊗ₜ[ℂ] Pi.single (.inr k) 1) -
    (Pi.single (.inr k) 1 ⊗ₜ[ℂ] Pi.single (.inl k) 1)

theorem hEndPositiveSymplecticTensor_sum :
    (endPositiveSymplecticTensor m) = ∑ k, (endPositiveBasisTensor m) k := by
  classical
  apply (endPositiveTensorMatrix m).injective
  change (endPositiveTensorMatrix m) ((endPositiveTensorMatrix m).symm (-Matrix.J (Fin (1 + m)) ℂ)) = _
  rw [LinearEquiv.apply_symm_apply, map_sum]
  simp only [endPositiveBasisTensor, map_sub, hEndPositiveTensorMatrix_tmul]
  ext (i | i) (j | j) <;>
    simp [Matrix.sum_apply, Matrix.J, Matrix.vecMulVec, Matrix.one_apply, Pi.single_apply,
      eq_comm, Finset.sum_neg_distrib]
  all_goals
    rw [Finset.sum_eq_single j]
    · by_cases h : i = j
      · subst i
        simp
      · rw [if_neg h, if_pos rfl]
        exact (if_neg (fun he ↦ h (by cases he; rfl))).symm
    · intro k _ hk
      exact if_neg (fun he ↦ hk (by cases he; rfl))
    · simp

theorem hEndPositiveSymplecticTensor_fixed
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
    TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id (endPositiveSymplecticTensor m) +
      TensorProduct.map LinearMap.id (minusculeDefiningLieHom X) (endPositiveSymplecticTensor m) = 0 := by
  let J := Matrix.J (Fin (1 + m)) ℂ
  have hM (z : (endPositiveDefining m) ⊗[ℂ] (endPositiveDefining m)) :
      (endPositiveTensorMatrix m)
        (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id z +
          TensorProduct.map LinearMap.id (minusculeDefiningLieHom X) z) =
        X.val * (endPositiveTensorMatrix m) z + (endPositiveTensorMatrix m) z * X.val.transpose := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul]
    | tmul v u =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_add, hEndPositiveTensorMatrix_tmul]
      change Matrix.vecMulVec (X.val.mulVec v) u + Matrix.vecMulVec v (X.val.mulVec u) = _
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
    | add z t hz ht =>
      simp only [map_add, Matrix.mul_add, Matrix.add_mul] at hz ht ⊢
      rw [add_add_add_comm, hz, ht]
      abel
  have hskew : X.val.transpose * J = J * (-X.val) :=
    (mem_skewAdjointMatricesSubmodule J X.val).mp X.property
  have hneg : -(J * X.val.transpose) = X.val * J := by
    calc
      _ = J * (X.val.transpose * J) * J := by
        calc
          _ = (J * X.val.transpose) * (J * J) := by
            rw [show J * J = -1 from Matrix.J_squared (Fin (1 + m)) ℂ]
            simp
          _ = _ := by noncomm_ring
      _ = J * (J * (-X.val)) * J := by rw [hskew]
      _ = ((J * J) * (-X.val)) * J := by noncomm_ring
      _ = _ := by rw [show J * J = -1 from Matrix.J_squared (Fin (1 + m)) ℂ]; simp
  apply (endPositiveTensorMatrix m).injective
  rw [hM, map_zero]
  change X.val * ((endPositiveTensorMatrix m) ((endPositiveTensorMatrix m).symm (-J))) +
    (endPositiveTensorMatrix m) ((endPositiveTensorMatrix m).symm (-J)) * X.val.transpose = 0
  rw [LinearEquiv.apply_symm_apply, Matrix.mul_neg, Matrix.neg_mul, hneg, neg_add_cancel]

end ClassicalFPP.SectionFive.Chamber
