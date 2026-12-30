import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.SectionFiveInductionMultiplicity

/-! Splitting the continuous inducing parameter from the compact degree on the fixed Levi. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  quaternionicResidualOrdinarySymmetricCoefficient quaternionicLieCentralizerHopfIdeal
  OrdinaryInduction.NormalizedData.parameterFunctor

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance (c : Fin s → ℝ) :
    CommRing (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) :
    Algebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) :
    Module ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := Algebra.toModule
private local instance (c : Fin s → ℝ) :
    HopfAlgebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) : (quaternionicResidualOrdinaryLeviPair s m c).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m c

local notation "d₀" => quaternionicResidualRegularParameters s
local notation "Df" => quaternionicResidualOrdinaryParabolic s m d₀
local notation "fineData" => quaternionicResidualOrdinaryNormalizedData s m d₀
local notation "originalPair" => originalQuaternionicSymplecticCartanPair (s + m) s

theorem quaternionicLeviParameter_add (degrees : Fin s → ℕ) (c : Fin s → ℝ)
    (v : quaternionicResidualOrdinaryLevi s m d₀) :
    (quaternionicResidualOrdinaryLeviParameters s m degrees c).differential v =
      (quaternionicResidualOrdinaryLeviParameters s m degrees 0).differential v +
        (quaternionicResidualOrdinaryLeviParameters s m 0 c).differential v := by
  simp only [quaternionicResidualOrdinaryLeviParameters_differential,
    Pi.zero_apply, Complex.ofReal_zero, Nat.cast_zero, zero_div, sub_zero]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by ring)

theorem quaternionicResidualOrdinaryCoefficientShift (degrees : Fin s → ℕ) (c : Fin s → ℝ) :
  let Z₀ := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
  let fineContinuous := quaternionicResidualOrdinaryStandardParameters s m 0 c
  let fineNormalized := ((fineData).parameterFunctor fineContinuous (originalPair).preservesBracket).obj Z₀
  let rawCoefficient := quaternionicResidualOrdinarySymmetricCoefficient s m degrees
  let originalParameter := quaternionicResidualOrdinaryStandardParameters s m degrees c
  let originalEvaluation := (fineData).parameterEvaluation (originalPair).preservesBracket
    originalParameter rawCoefficient
  let fineEvaluation := (fineData).parameterEvaluation (originalPair).preservesBracket fineContinuous Z₀
  ∃ e : ((fineData).parameterFunctor originalParameter (originalPair).preservesBracket).obj
      rawCoefficient ≅ fineNormalized,
    fineEvaluation.comp (Representations.linearMap e.hom) = originalEvaluation := by
  intro Z₀ fineContinuous fineNormalized rawCoefficient originalParameter originalEvaluation fineEvaluation
  have hFineAdd (v : (fineData).parabolicData.parabolic) : originalParameter.differential v =
      (quaternionicResidualOrdinaryLeviParameters s m degrees 0).differential
        ((fineData).parabolicData.projection v) + fineContinuous.differential v := by
    let ev (χ : PairCharacter (fineData).parabolicData.parabolicPair) := χ.differential v
    have h₁ := congrArg ev
      (quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m degrees c)
    have h₀ := congrArg ev
      (quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m 0 c)
    exact h₁.trans ((quaternionicLeviParameter_add s m degrees c ((fineData).parabolicData.projection v)).trans
      (congrArg (fun z : ℂ ↦ (quaternionicResidualOrdinaryLeviParameters s m degrees 0).differential ((fineData).parabolicData.projection v) + z) h₀.symm))
  exact parameterIso_of_coefficientShift fineData (originalPair).preservesBracket
    originalParameter fineContinuous (quaternionicResidualOrdinaryLeviParameters s m degrees 0)
    rawCoefficient rfl rfl rfl hFineAdd

end ClassicalFPP.SectionFive
