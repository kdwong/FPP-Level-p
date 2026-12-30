import AlgebraicFPP.Symplectic.ChamberExchangeUnits
import ClassicalFPP.SectionFiveQuaternionicFrobeniusDetectingFactor
import ClassicalFPP.SectionFiveMinusculeLongRaising
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights

/-! The highest line of the negative compact type for a pair of ordered coordinates. -/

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

variable {n : ℕ}
local notation "S" => (n + 1)
variable (lam : Weight (n + 1)) (lowestNegativeType : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (hLowestNegativeType : OriginalCompactTypeHighest n lowestNegativeType
      (minusculeRowWeight (fun i ↦ (lam i : ℂ))))

include hLowestNegativeType

theorem hLowestNegativeExchangeHighest (b : Fin 2 ↪ Fin S) (hOrder : b 1 < b 0) :
    ∃ v : Fin lowestNegativeType.dim → ℂ, v ≠ 0 ∧
      (∀ j : Fin S, quaternionicCompactMatrixAction S lowestNegativeType.action
        (minusculeDiagonal (Pi.single j (1 : ℂ))).val v = (lam j : ℂ) • v) ∧
      (∀ x y : ℂ, quaternionicCompactMatrixAction S lowestNegativeType.action
        (exchangePlaneLeviLieHom b (exchangeH x y, 0)) v =
          ((lam (b 1) : ℂ) * x + (lam (b 0) : ℂ) * y) • v) ∧
      quaternionicCompactMatrixAction S lowestNegativeType.action
        (exchangePlaneLeviLieHom b (exchangeE 0, 0)) v = 0 ∧
      quaternionicCompactMatrixAction S lowestNegativeType.action
        (exchangePlaneLeviLieHom b (exchangeE 1, 0)) v = 0 := by
  letI := lowestNegativeType.action
  let d := (lieAction (Fin lowestNegativeType.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv S).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin S) ℂ)
      (Fin lowestNegativeType.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin S) ℂ)
      (Fin lowestNegativeType.dim → ℂ) := LieModule.compLieHom _ d
  obtain ⟨v, hv⟩ := hLowestNegativeType
  have hWeight := (LieModule.mem_weightSpace _ _).mp hv.2.1
  have hCartan (a : Fin S → ℂ) : quaternionicCompactMatrixAction S lowestNegativeType.action
      (minusculeDiagonal a).val v = (∑ j, a j * (lam j : ℂ)) • v := by
    have h := hWeight (minusculeDiagonal a)
    change quaternionicCompactMatrixAction S lowestNegativeType.action (minusculeDiagonal a).val v =
      minusculeRowWeight (fun j ↦ (lam j : ℂ)) (minusculeDiagonal a) • v at h
    simpa only [minusculeRowWeight, LinearMap.sum_apply, LinearMap.smul_apply,
      minusculeCartanCoordinate_diagonal, smul_eq_mul, mul_comm] using h
  refine ⟨v, hv.1, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa [Pi.single_apply] using hCartan (Pi.single j 1)
  · intro x y
    let a₀ : Fin 2 → ℂ := ![y, x]
    have hH : exchangeH x y = (minusculeDiagonal a₀).val := by
      apply Subtype.ext
      ext (u | u) (v | v) <;> fin_cases u <;> fin_cases v <;>
        simp [exchangeH, exchangeCartan, a₀, minusculeDiagonal, SectionFour.symplecticLevi,
          SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.diagonal_apply]
    have hz : (minusculeDiagonal (fun _ : ExchangePlaneComplement b ↦ (0 : ℂ))).val = 0 := by
      apply Subtype.ext
      simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix]
    rw [hH, ← hz, exchangePlaneLeviLieHom_diagonal, hCartan]
    congr 1
    rw [← (exchangePlaneIndexEquiv b).sum_comp (fun j ↦
      Sum.elim a₀ (fun _ : ExchangePlaneComplement b ↦ (0 : ℂ))
        ((exchangePlaneIndexEquiv b).symm j) * (lam j : ℂ)), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
    simp only [exchangePlaneIndexEquiv_left, a₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [hExchangePlaneLeviDifference]
    exact hv.2.2 _ (hExchangeDifferencePositive _ _ hOrder)
  · rw [hExchangePlaneLeviLong, map_smul, LinearMap.smul_apply]
    exact (congrArg (fun w : Fin lowestNegativeType.dim → ℂ ↦ (1 / 2 : ℂ) • w)
      (minuscule_highest_longRoot_annihilates n _ v hv (b 0))).trans (smul_zero _)

end ClassicalFPP.SectionFive.Chamber
