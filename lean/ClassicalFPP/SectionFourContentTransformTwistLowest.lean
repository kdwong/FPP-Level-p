import ClassicalFPP.SectionFourContentTransformInput
import ClassicalFPP.SectionFourGradedCommonCharacter
import ClassicalFPP.SectionFourOriginalCentralSign
import ClassicalFPP.SectionFourParabolicTwistLowest

/-! The common determinant twist for every odd monotone content transformation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "D" => originalNativeCompactWeightData n
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "H" => originalNativeCompactCartanParameter n (originalGradingSignVector c)
local notation "χ" => originalGradedCommonDeterminantCharacter n c

/-- Every positive compact root remains in the transformed original parabolic. -/
theorem contentTransformParabolic_compact_positive :
    positiveRootSubalgebra (originalNativeCompactCartan n)
        (originalNativeCompactWeightData n).positiveElement ≤
      (Q).q.comap (originalSymplecticCartanPair n).k.incl := by
  intro X hX
  exact originalGradedParabolic_le_contentTransform n F hmono hodd (signedContent μ)
    (original_compact_positive_le_parabolic n μ hμ hX)

variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (contentTransformParabolic n μ hμ F hmono hodd hs))
local notation "κ" => parabolicCharacterWeight C (χ)
include C

/-- Occurring highest weights have a common value on the actual sign-central tangent. -/
theorem contentTransformLevi_highestWeights_sign_eq
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType B) (ξ η : C.Weight)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction)
    (hξ : C.IsLeviHighestWeight τ ξ) (hη : C.IsLeviHighestWeight σ η) :
    ξ H = η H := by
  obtain ⟨u, hu, huT, _⟩ := hξ
  obtain ⟨v, hv, hvT, _⟩ := hη
  have ht : (Q).leviPair.inclusion (C.tangent H) = originalGradingSignCentral n c :=
    Subtype.ext (C.tangent_eq H)
  apply occurring_central_tangent_weights_eq Z hZ
    (compactLeviComplexAlgebraicPointsSeparate n c) (C.tangent H) _ _
    τ σ hτ hσ (ξ H) (η H) u v hu hv (huT H) (hvT H)
  · intro Y
    exact (congrArg (fun z : (Q).l ↦ ⁅z, Y⁆) ht).trans
      (originalGradingSignCentral_central n c Y)
  · intro p
    exact (congrArg (atPoint p (Q).leviPair.adjoint) ht).trans
      ((originalGradingSignCentral_fixed_all n c p).trans ht.symm)

/-- The common determinant cross term is constant on all occurring highest weights. -/
theorem contentTransformCommonTwist_cross
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType B) (ξ η : C.Weight)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction)
    (hξ : C.IsLeviHighestWeight τ ξ) (hη : C.IsLeviHighestWeight σ η) :
    (D).weightForm κ ξ = (D).weightForm κ η := by
  have he := contentTransformLevi_highestWeights_sign_eq n μ hμ F hmono hodd hs C
    Z hZ τ σ ξ η hτ hσ hξ hη
  have hf (ζ : C.Weight) : (D).weightForm κ ζ =
      ((n + 1 : ℕ) : ℝ) * (ζ H).re :=
    originalGradedCommonDeterminantWeight_form n c C.tangent C.tangent_eq ζ
  exact (hf ξ).trans ((congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℝ) * z.re) he).trans
    (hf η).symm)

/-- The actual common character retains precisely the same highest-weight vectors. -/
theorem contentTransformCommonTwist_highestWeight_iff
    (τ : LeviCompactType B) (ξ : C.Weight) :
    C.IsLeviHighestWeight (characterTwistLeviType (χ).value τ) (ξ + κ) ↔
      C.IsLeviHighestWeight τ ξ :=
  parabolicCharacter_highestWeight_iff C
    (contentTransformParabolic_compact_positive n μ hμ F hmono hodd hs) (χ) τ ξ

/-- The common determinant twist preserves all lowest compact types of
the actual transformed Levi, in both directions and with every tied minimum. -/
theorem contentTransformCommonTwist_lowest_iff
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (ξ : C.Weight) :
    C.IsLeviLowest (pairCharacterTwist (χ) Z)
      (characterTwistLeviType (χ).value τ) (ξ + κ) ↔ C.IsLeviLowest Z τ ξ :=
  parabolicCharacter_lowest_iff C (χ) Z
    (contentTransformParabolic_compact_positive n μ hμ F hmono hodd hs)
    (contentTransformCommonTwist_cross n μ hμ F hmono hodd hs C Z hZ) τ ξ

end ClassicalFPP.SectionFour
