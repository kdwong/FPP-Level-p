import ClassicalFPP.SectionFiveQuaternionicOrdinarySplitFibre

/-! Normalized end induction on the original quaternionic group.

The datum has one quaternionic line and residual rank m. The original
half-density, compensated symmetric coefficient, and induction evaluation
are retained.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (m : ℕ)
local notation "d" => quaternionicResidualRegularParameters 1
local notation "ε" => signaturePlaneSign (Fin (1 + m)) (Fin 1)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (1 + m) 1
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates 1 m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData 1 m d
local notation "Z" k => quaternionicResidualOrdinarySymmetricCoefficient 1 m ![k]
local notation "χ" k:max x:max => quaternionicResidualOrdinaryStandardParameters 1 m ![k] ![x]
local notation "W" k:max x:max => pairCharacterTwist (χ k x) ((N).inflationFunctor.obj (Z k))
local notation "H" => quaternionicResidualOrdinarySplitParabolicElement 1 m ![1]

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair 1 m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation 1 m d

/-- The actual original end half-density has split differential `2m+3`.
This is a specialization of the full original Cartan calculation. -/
theorem quaternionicEndOriginalHalfDensity_split :
    (N).halfDensity.differential H = 2 * (m : ℂ) + 3 := by
  simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, Fin.val_zero, Nat.cast_zero,
    Complex.ofReal_one, mul_zero, zero_add, add_zero, mul_one] using
    quaternionicResidualOrdinaryHalfDensity_arbitrary_split 1 m ![1]

/-- In every compact degree, the original compensated coefficient has
split action `2x+2m+3`. The compact degree cancels in the proved formula. -/
theorem quaternionicEndOriginalNormalizedFibre_split (k : ℕ) (x : ℝ) (z : (W k x).V) :
    (W k x).action H z = (2 * (x : ℂ) + 2 * (m : ℂ) + 3) • z := by
  have ht : Pi.single (⟨0, by omega⟩ : Fin 1) (1 : ℝ) = ![1] := by
    ext i
    fin_cases i <;> simp [Pi.single_apply]
  have hx : ![x] (⟨0, by omega⟩ : Fin 1) = x := rfl
  simpa only [ht, hx] using
    quaternionicResidualOrdinaryNormalizedFibre_first_end 1 m (by omega) ![k] ![x] z

private theorem first_split_scalar (x : ℝ) :
    (∑ i : Fin 1, (2 * (![x] i : ℂ) + 4 * (i.val : ℂ) +
      2 * (m : ℂ) + 3) * (![(1 : ℝ)] i : ℂ)) =
      2 * (x : ℂ) + 2 * (m : ℂ) + 3 := by
  simp [Fin.sum_univ_one]

/-- Split evaluation of the actual original end standard module, with
the same full normalization. Residual rank zero is included. -/
abbrev quaternionicEndOriginalStandardEvaluation_split (k : ℕ) (x : ℝ) :=
  (P).ordinary_evaluation_of_scalar (quaternionicResidualOrdinaryLeviPair 1 m d)
    (N) (χ k x) (Z k) H (H).val rfl (2 * (x : ℂ) + 2 * (m : ℂ) + 3)
    (fun z ↦ (quaternionicResidualOrdinarySplitFibre_action 1 m ![k] ![x] ![1] z).trans
      (congrArg (fun a : ℂ ↦ a • z) (first_split_scalar m x)))

end ClassicalFPP.SectionFive
