import AlgebraicFPP.Symplectic.SplitMatrixReflection
import ClassicalFPP.SectionFourRawContentDatum
import ClassicalFPP.SectionFourPairCharacterInfinitesimalShift

/-! Reflection of the actual restored parameter on every nonzero
absolute content fibre of the fine split symplectic Levi. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open Langlands.HarishChandra
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ id monotone_id (fun _ ↦ rfl) hc
local notation "𝒞" => contentTransformBottomLayerCartan n μ hμ id monotone_id (fun _ ↦ rfl) hc
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "K" => pairCharacterCartanShift (Q) (χ)
local notation "ξ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "P" => originalSymplecticCartanPair n
local notation "ω" => contentTransformTwistedWeight n μ hμ id monotone_id (fun _ ↦ rfl) hc (𝒞) μ
local notation "B" => originalNativeFullWeightBasis n
variable {X : HC.{0} (splitSymplecticPresentation n).pair}
  {ξ₀ : Module.Dual ℂ (originalNativeCompactCartan n)}
  (Z : ABPTV.CorrespondingLeviDatum
    (contentTransformBottomLayerCartan n μ hμ id monotone_id (fun _ ↦ rfl) hc) X
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) ξ₀)
local notation "v" => (B).repr (Z.parameter + (Q).rhoU)
variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "σ" => contentLocalNativeHeightOrder c a ha μ hμ
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "r" => contentLocalNativeOrderedCartan c a ha μ hμ

local notation "ι" => (σ).trans (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm

theorem selected_level_reflection [Nonempty (Fin m)] :
    let u := fun i : Fin m ↦ (compactFactorSigns p q ((σ) i) : ℂ) *
      (v) ((axes).symm (.inl ((σ) i)))
    ∃ π : Equiv.Perm (Fin m), ∀ i, u (π i) = 2 * (a : ℂ) - u i := by
  intro u
  let τ := characterTwistLeviType (χ).value Z.lowestType
  let W := pairCharacterTwist (χ) Z.inducing
  have hl : (𝒞).IsLeviLowest W τ (ω) := by
    have hw : (ω) = Z.lowestWeight + parabolicCharacterWeight (𝒞) (χ) := by
      let w : (𝒞).Weight := (ξ)
      have hw' : Z.lowestWeight = w - (𝒞).noncompactShift :=
        eq_sub_iff_add_eq.mpr Z.weight_shift.symm
      exact congrArg (fun wt₁ : (𝒞).Weight ↦ wt₁ + parabolicCharacterWeight (𝒞) (χ)) hw'.symm
    rw [hw]
    exact (contentTransformCommonTwist_lowest_iff n μ hμ id monotone_id
      (fun _ ↦ rfl) hc (𝒞) Z.inducing Z.irreducible Z.lowestType Z.lowestWeight).mpr Z.lowest
  have hχ := pairCharacterTwist_hasLeviInfinitesimalCharacter (Q) (χ)
    Z.inducing Z.parameter Z.character
  letI : Nonempty (Fin ((contentLevelIndexSet (id ∘ c) a).card +
      (contentLevelIndexSet (id ∘ c) (-a)).card)) := (inferInstance : Nonempty (Fin m))
  obtain ⟨π,hπ⟩ := single_level_reflection n μ hμ id monotone_id (fun _ ↦ rfl) hc a ha
    W τ hl Z.parameter hχ (rawContentDatum_content μ hμ a ha)
  refine ⟨π,fun i ↦ ?_⟩
  have h := hπ i
  have he := contentTransformFullParameter_matrix_row n μ hμ id monotone_id
    (fun _ ↦ rfl) hc a ha Z.parameter
  rw [he,he] at h
  change u (π i) + (contentLevelDelta c a : ℂ) =
    2 * ((a + contentLevelDelta c a : ℝ) : ℂ) - (u i + (contentLevelDelta c a : ℂ)) at h
  rw [Complex.ofReal_add] at h
  linear_combination h

end ClassicalFPP.SectionFour
