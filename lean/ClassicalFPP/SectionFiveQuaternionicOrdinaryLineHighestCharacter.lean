import ClassicalFPP.SectionFiveQuaternionicOrdinaryNormalizedLineCoordinates

/-! The original Borel eigencharacter of the normalized quaternionic line. -/

noncomputable section
open Matrix ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem symmetricPowerDerivation_highest (T : Module.End ℂ (ℂ × ℂ))
    (a : ℂ) (hT : T (1, 0) = a • (1, 0)) (k : ℕ) :
    symmetricPowerDerivation T k (quaternionicLineComplexHighest k) =
      ((k : ℂ) * a) • quaternionicLineComplexHighest k := by
  classical
  rw [quaternionicLineComplexHighest, symmetricPowerDerivation_tprod]
  have ht (i : Fin k) :
      SymmetricPower.tprod ℂ (Function.update (fun _ : Fin k ↦ ((1, 0) : ℂ × ℂ)) i
        (T (1, 0))) = a • quaternionicLineComplexHighest k := by
    rw [hT]
    simpa only [Function.update_eq_self, quaternionicLineComplexHighest] using
      (SymmetricPower.tprod ℂ (ι := Fin k) (M := ℂ × ℂ)).map_update_smul
        (fun _ ↦ (1, 0)) i a (1, 0)
  simp only [ht, Finset.sum_const, Finset.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rfl

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (s m : ℕ) (i : Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- For every upper triangular positive Levi block, the original
highest line has eigencharacter with diagonal weights
$(x+k/2,x-k/2)$. Both the vector and the Levi homomorphism are prescribed. -/
theorem quaternionicResidualOrdinaryNormalizedSymmetricLine_highest_character
    (k : ℕ) (x : ℝ) (X : L)
    (htri : quaternionicResidualOrdinaryPositiveLineMatrix s m i X 1 0 = 0) :
    let Z := pairCharacterTwist
      (quaternionicResidualOrdinaryLineParameter s m i (x - (k : ℝ) / 2))
      (quaternionicResidualOrdinarySymmetricLine s m i k)
    let C : Z.V ≃ₗ[ℂ] Sym[ℂ]^k (ℂ × ℂ) :=
      quaternionicResidualOrdinarySymmetricLineCoordinates s m i k
    let A := quaternionicResidualOrdinaryPositiveLineMatrix s m i X
    let v := C.symm (quaternionicLineComplexHighest k)
    let a := (x : ℂ) + (k : ℂ) / 2
    let b := (x : ℂ) - (k : ℂ) / 2
    let ρ : Module.End ℂ Z.V := Z.action X
    ρ v =
      (a * A 0 0 + b * A 1 1) • v := by
  intro Z C A v a b ρ
  let T := (LinearEquiv.finTwoArrow ℂ ℂ).conj (Matrix.toLinAlgEquiv' A)
  have hT : T (1, 0) = A 0 0 • (1, 0) := by
    change (LinearEquiv.finTwoArrow ℂ ℂ) (A.mulVec
      ((LinearEquiv.finTwoArrow ℂ ℂ).symm (1, 0))) = _
    simp [Matrix.mulVec, Fin.sum_univ_two, T, A, htri]
  have hC : C v = quaternionicLineComplexHighest k := C.apply_symm_apply _
  have h := quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_action s m i k x X v
  have hD := symmetricPowerDerivation_highest T (A 0 0) hT k
  apply C.injective
  rw [map_smul, hC]
  change C ((quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).action X v) = _
  refine h.trans ?_
  change symmetricPowerDerivation T k (C v) +
    (((x : ℂ) - (k : ℂ) / 2) * A.trace) • C v = _
  rw [hC, hD, ← add_smul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, a, b]
  ring

end ClassicalFPP.SectionFive
