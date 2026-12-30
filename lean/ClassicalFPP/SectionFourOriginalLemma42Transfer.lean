import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalPieriTheorem
import ClassicalFPP.SectionFourOriginalFoldedWitness
import ClassicalFPP.SectionFourOriginalReversalTransfer
import ClassicalFPP.SectionFourOriginalBottomInput

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

section Input

variable (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
variable (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))

local notation "D" => originalNativeCompactWeightData (n + 1)
variable (C₀ : BottomLayerCartan (originalNativeCompactWeightData (n + 1))
  (originalContentParabolic (n + 1) μ hμ hc))
  (I₀ : ABPTV.BottomLayerInput C₀ X)
local notation "C" => C₀
local notation "I" => I₀
local notation "Q" => originalContentParabolic (n + 1) μ hμ hc
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ
local notation "κ" => (originalCommonDeterminantWeight (n + 1) μ hμ hc (C) : (C).Weight)
local notation "ω" => (originalNativeCompactWeight (n + 1) : (Fin (n + 1) → ℂ) → (C).Weight)
local notation "T" => pairCharacterTwist χ ((I).selectedLevi h23).inducing
local notation "ξ" => ((I).selectedLevi h23).lowestWeight
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)

include h23

private theorem compact_transfer_of_layer_input
    (hI : I₀.weight = originalNativeCompactWeight (n + 1) (fun k ↦ (μ k : ℂ)))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (T).InvariantHermitianForm ((Q).leviPairConjugation (C).realAdjoint))
    (hb : b.toForm.Nondegenerate)
    (ν : Fin (n + 1) → ℤ) (ε : UnitaryDirection) (i j : Fin (n + 1))
    (hp : 0 < signedContent ν i) (hn : signedContent ν j < 0)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε i j))
    (τ₀ τ₁ : LeviCompactType B) :
    let w₀ : (C).Weight := ω (fun k ↦ (ν k : ℂ))
    let w₁ : (C).Weight := ω (fun k ↦ (unfoldedDirectionalWeight ν ε i j k : ℂ))
    (C).IsLeviLowest (T) τ₀ ((ξ + (w₀ - (I).weight)) + κ) →
    (C).IsLeviHighestWeight τ₁ ((ξ + (w₁ - (I).weight)) + κ) →
    ∀ (u : τ₀.isotypic (T).coaction) (v : τ₁.isotypic (T).coaction),
      (b.toForm u u).re * (b.toForm v v).re < 0 →
      Antitone ν ∧ Antitone (unfoldedDirectionalWeight ν ε i j) ∧
      (match ε with
      | .plus => IsHorizontalTwoStrip ν (unfoldedDirectionalWeight ν ε i j)
      | .minus => IsHorizontalTwoStrip (unfoldedDirectionalWeight ν ε i j) ν) ∧
      (∀ a : Fin n, signedContent μ a.castSucc - signedContent μ a.succ ≤
        (μ a.castSucc : ℝ) - μ a.succ + 1) ∧
      IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  intro w₀ w₁ hlow hτ₁ u v hopposite
  have hsurj : Function.Surjective (characterTwistLeviType (χ).value) :=
    fun τ ↦ ⟨characterTwistLeviType (χ).value⁻¹ τ, characterTwistLeviType_cancel (χ).value τ⟩
  obtain ⟨σ₀, rfl⟩ := hsurj τ₀
  obtain ⟨τ, hτ, _⟩ := original_twisted_lowest_has_ambient_lowest
    μ hμ hc (C) (I) h23 hI ν σ₀ (by simpa only [hI] using hlow)
  have hν : Antitone ν := originalCompactType_highestWeight_antitone τ ν hτ
  obtain ⟨hstrip, hindef⟩ := original_folded_compact_witness_indefinite
    μ hμ hc (C) (I) h23 (original_rational_tensor_occurrence n)
    H hH b hb ν hν ε i j hp hn hrows (characterTwistLeviType (χ).value σ₀) τ₁
    hlow hτ₁ u v hopposite
  exact ⟨hν, unfoldedDirectionalWeight_dominant ν hν ε i j hp hn hrows,
    hstrip, adjacent_content_bound μ hμ, hindef⟩

end Input

variable (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
variable (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
  (hlowδ : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
  (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))

local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "C" => originalContentBottomLayerCartan (n + 1) μ hμ hc
local notation "Q" => originalContentParabolic (n + 1) μ hμ hc
local notation "I" => originalContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlowδ hδ
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ
local notation "κ" => originalCommonDeterminantWeight (n + 1) μ hμ hc (C)
local notation "ω" => originalNativeCompactWeight (n + 1)
local notation "T" => pairCharacterTwist χ ((I).selectedLevi h23).inducing
local notation "ξ" => ((I).selectedLevi h23).lowestWeight
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)

include h23 hX hlowδ hδ

/-- The compact transfer uses the constructed original Cartan, its
actual signed-content parabolic and the supplied Theorem 2.3. The
tensor occurrence and dominance of the shifted lowest row are proved. -/
theorem original_lemma42_compact_transfer
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (T).InvariantHermitianForm ((Q).leviPairConjugation (C).realAdjoint))
    (hb : b.toForm.Nondegenerate)
    (ν : Fin (n + 1) → ℤ) (ε : UnitaryDirection) (i j : Fin (n + 1))
    (hp : 0 < signedContent ν i) (hn : signedContent ν j < 0)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε i j))
    (τ₀ τ₁ : LeviCompactType B) :
    let w₀ : (C).Weight := ω (fun k ↦ (ν k : ℂ))
    let w₁ : (C).Weight := ω (fun k ↦ (unfoldedDirectionalWeight ν ε i j k : ℂ))
    (C).IsLeviLowest (T) τ₀ ((ξ + (w₀ - (I).weight)) + κ) →
    (C).IsLeviHighestWeight τ₁ ((ξ + (w₁ - (I).weight)) + κ) →
    ∀ (u : τ₀.isotypic (T).coaction) (v : τ₁.isotypic (T).coaction),
      (b.toForm u u).re * (b.toForm v v).re < 0 →
      Antitone ν ∧ Antitone (unfoldedDirectionalWeight ν ε i j) ∧
      (match ε with
      | .plus => IsHorizontalTwoStrip ν (unfoldedDirectionalWeight ν ε i j)
      | .minus => IsHorizontalTwoStrip (unfoldedDirectionalWeight ν ε i j) ν) ∧
      (∀ a : Fin n, signedContent μ a.castSucc - signedContent μ a.succ ≤
        (μ a.castSucc : ℝ) - μ a.succ + 1) ∧
      IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  exact compact_transfer_of_layer_input μ hμ hc X h23 (C) (I) rfl H hH b hb ν ε i j hp hn hrows τ₀ τ₁

end ClassicalFPP.SectionFour
