import ClassicalFPP.SectionFiveQuaternionicOrdinaryNormalization
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactTangent
import ClassicalFPP.CartanOrdinaryReciprocity

/-! Ordinary compact Frobenius reciprocity for the original residual quaternionic parabolic. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

private theorem ordinaryNormalized_relative :
    (N).parabolicData = quaternionicResidualOrdinaryRelativeData s m d := rfl

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

/-- Evaluation at the identity gives compact Frobenius reciprocity for
the actual normalized quaternionic ordinary parabolic, by Section 4. -/
theorem quaternionicResidualOrdinaryParameterEvaluation_bijective
    (χ : PairCharacter (N).parabolicData.parabolicPair) (Z : GKModule.{0} M)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V) :
    Function.Bijective ((N).parameterEvaluationCompactHom (P).preservesBracket χ Z c) := by
  have hs : (N).parabolicData.parabolic.toSubmodule ⊔ (P).k.toSubmodule = ⊤ := by
    have he := congrArg
      (fun R : RelativeNormalizedInductionData (P).pairCoordinates M ↦
        R.parabolic.toSubmodule ⊔ (P).k.toSubmodule = ⊤)
      (ordinaryNormalized_relative s m d)
    exact he.mpr (quaternionicResidualOrdinaryParabolic_compact_sum s m d)
  have hi : ∀ x : (N).parabolicData.parabolic, x.val ∈ (P).k →
      x ∈ (N).parabolicData.parabolicPair.inclusion.range := by
    have he := congrArg
      (fun R : RelativeNormalizedInductionData (P).pairCoordinates M ↦
        ∀ x : R.parabolic, x.val ∈ (P).k → x ∈ R.parabolicPair.inclusion.range)
      (ordinaryNormalized_relative s m d)
    exact he.mpr (quaternionicResidualOrdinaryParabolic_tangent_intersection s m d)
  exact (P).ordinaryParameterEvaluation_bijective M N
    (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s) hs hi χ Z c

end ClassicalFPP.SectionFive
