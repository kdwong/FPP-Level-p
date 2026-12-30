import ClassicalFPP.SectionFiveQuaternionicOrdinaryNormalizedLineCoordinates

/-! The original Borel eigencharacter of the normalized quaternionic line. -/

noncomputable section
open Matrix ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem triangular_symmetric_character (k : ℕ) (x : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (htri : A 1 0 = 0) :
    let T := (LinearEquiv.finTwoArrow ℂ ℂ).conj (Matrix.toLinAlgEquiv' A)
    symmetricPowerDerivation T k (quaternionicLineComplexHighest k) +
      (((x : ℂ) - (k : ℂ) / 2) * A.trace) • quaternionicLineComplexHighest k =
      (((x : ℂ) + (k : ℂ) / 2) * A 0 0 + ((x : ℂ) - (k : ℂ) / 2) * A 1 1) •
        quaternionicLineComplexHighest k := by
  intro T
  have hT : T (1, 0) = A 0 0 • (1, 0) := by
    change (LinearEquiv.finTwoArrow ℂ ℂ) (A.mulVec
      ((LinearEquiv.finTwoArrow ℂ ℂ).symm (1, 0))) = _
    simp [Matrix.mulVec, Fin.sum_univ_two, T, htri]
  rw [symmetricPowerDerivation_highest T (A 0 0) hT k, ← add_smul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  ring

private theorem highest_of_line_coordinates {V : Type} [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (x : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (C : V ≃ₗ[ℂ] Sym[ℂ]^k (ℂ × ℂ)) (ρ : Module.End ℂ V)
    (hρ : ∀ v, C (ρ v) =
      symmetricPowerDerivation ((LinearEquiv.finTwoArrow ℂ ℂ).conj (Matrix.toLinAlgEquiv' A)) k (C v) +
        (((x : ℂ) - (k : ℂ) / 2) * A.trace) • C v)
    (htri : A 1 0 = 0) :
    let v := C.symm (quaternionicLineComplexHighest k)
    ρ v = (((x : ℂ) + (k : ℂ) / 2) * A 0 0 + ((x : ℂ) - (k : ℂ) / 2) * A 1 1) • v := by
  intro v
  have hv : C v = quaternionicLineComplexHighest k := C.apply_symm_apply _
  apply C.injective
  rw [hρ, map_smul, hv]
  exact triangular_symmetric_character k x A htri

/-- For every upper triangular positive Levi block, the original
highest line has eigencharacter with diagonal weights
$(x+k/2,x-k/2)$. Both the vector and the Levi homomorphism are prescribed. -/
abbrev quaternionicResidualOrdinaryNormalizedSymmetricLine_highest_character
    (k : ℕ) (x : ℝ) (X : L)
    (htri : quaternionicResidualOrdinaryPositiveLineMatrix s m i X 1 0 = 0) :=
  highest_of_line_coordinates k x (quaternionicResidualOrdinaryPositiveLineMatrix s m i X)
    (quaternionicResidualOrdinarySymmetricLineCoordinates s m i k)
    ((quaternionicResidualOrdinaryNormalizedSymmetricLine s m i k x).action X)
    (quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_action s m i k x X) htri

end ClassicalFPP.SectionFive
