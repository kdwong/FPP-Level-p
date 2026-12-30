import AlgebraicFPP.Symplectic.OrdinaryRadicalAnnihilation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryNormalization
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.SectionFourPositiveCharacters

/-! Trivial radical action in the original normalized ordinary induction.

The positive adjoint eigenspaces and the Levi projection are the existing
ones.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "n" => quaternionicResidualOrdinaryRadical s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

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
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

/-- Every character of the actual ordinary parabolic vanishes on its
positive radical. Positivity is used only to make the adjoint eigenvalue
nonzero; the radical eigenspace decomposition is quoted. -/
theorem quaternionicResidualOrdinaryCharacter_radical_zero
    (χ : q →ₗ⁅ℂ⁆ ℂ) (X : q) (hX : X.val ∈ n) : χ X = 0 := by
  have hH : H ∈ q := adjointCentralizer_le_nonnegative H (by
    change ⁅H, H⁆ = 0
    exact lie_self H)
  exact SectionFour.lieCharacter_positiveRootSubalgebra_eq_zero
    (h := adjointGradingAlgebra H) («q» := q) («H» := adjointGradingGenerator H) (hH := hH) (ψ := χ)
    (quaternionicResidualOrdinaryRadical_le_parabolic s m d) ⟨X.val, hX⟩

private theorem normalized_parabolic : (N).parabolicData.parabolic = q := rfl

private def normalizedParabolicEquiv : q ≃ₗ⁅ℂ⁆ (N).parabolicData.parabolic :=
  LieEquiv.refl

/-- The original normalized Levi projection is zero on the positive
radical, by the existing kernel characterization. -/
theorem quaternionicResidualOrdinaryNormalizedProjection_radical_zero
    (X : (N).parabolicData.parabolic) (hX : X.val ∈ n) :
    (N).parabolicData.projection X = 0 := by
  let Y := (normalizedParabolicEquiv s m d).symm X
  change quaternionicResidualOrdinaryLeviProjection s m d Y = 0
  exact (quaternionicResidualOrdinaryLeviProjection_kernel s m d Y).mpr hX

private theorem normalized_character_zero (X : (N).parabolicData.parabolic) (hX : X.val ∈ n)
    (η : PairCharacter (N).parabolicData.parabolicPair) : η.differential X = 0 := by
  let e := normalizedParabolicEquiv s m d
  have h := quaternionicResidualOrdinaryCharacter_radical_zero s m d
    (η.differential.comp e.toLieHom) (e.symm X) hX
  change η.differential (e (e.symm X)) = 0 at h
  simpa only [LieEquiv.apply_symm_apply] using h

/-- Any original Levi coefficient, inflated and twisted by any original
parabolic character with the actual half-density, has trivial action of
the original positive radical. No condition on the coefficient is needed. -/
theorem quaternionicResidualOrdinaryNormalizedFibre_radical_zero
    (Z : Representations M) (χ : PairCharacter (N).parabolicData.parabolicPair)
    (X : (N).parabolicData.parabolic) (hX : X.val ∈ n)
    (z : (pairCharacterTwist χ ((N).inflationFunctor.obj Z)).V) :
    (pairCharacterTwist χ ((N).inflationFunctor.obj Z)).action X z = 0 :=
  (N).fibre_annihilation χ Z X (quaternionicResidualOrdinaryNormalizedProjection_radical_zero s m d X hX)
    (normalized_character_zero s m d X hX) z

/-- The original induction evaluation is zero after acting by a positive
radical element, by the already established parabolic evaluation identity. -/
theorem quaternionicResidualOrdinaryNormalizedEvaluation_radical_zero
    (Z : Representations M) (χ : PairCharacter (N).parabolicData.parabolicPair)
    (X : (N).parabolicData.parabolic) (hX : X.val ∈ n)
    (w : (((N).parameterFunctor χ
      (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket).obj Z).V) :
    (N).parameterEvaluation
        (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ Z
        (((((N).parameterFunctor χ
          (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket).obj Z).action)
          X.val w) = 0 :=
  (N).evaluation_annihilation (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket
    χ Z X (quaternionicResidualOrdinaryNormalizedProjection_radical_zero s m d X hX)
    (normalized_character_zero s m d X hX) w

end ClassicalFPP.SectionFive
