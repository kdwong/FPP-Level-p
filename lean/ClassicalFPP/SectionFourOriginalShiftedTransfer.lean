import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourShiftedLowestTransfer
import ClassicalFPP.SectionFourOriginalDirectionalTransfer
import ClassicalFPP.SectionFourOriginalTwistLowest

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

variable (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "Q" => originalContentParabolic (n + 1) μ hμ hc
variable (C₀ : BottomLayerCartan (originalNativeCompactWeightData (n + 1))
  (originalContentParabolic (n + 1) μ hμ hc))
local notation "C" => C₀
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ
local notation "κ" => originalCommonDeterminantWeight (n + 1) μ hμ hc (C)
local notation "ω" => originalNativeCompactWeight (n + 1)

/-- A directional witness relative to any lowest type of the actual common
determinant twist transfers to the first noncompact level of the same
ambient module. In particular, the initial lowest type need not be the
one used to select the Levi datum in Theorem 2.3. -/
theorem original_shifted_directional_first_level_indefinite
    {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair}
    (I : ABPTV.BottomLayerInput (C) X) (h23 : ABPTV.Theorem23Statement (P))
    (hPRV : OriginalRationalTensorOccurrenceStatement n)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (pairCharacterTwist χ (I.selectedLevi h23).inducing).InvariantHermitianForm
      ((Q).leviPairConjugation (C).realAdjoint))
    (hb : b.toForm.Nondegenerate)
    (ν : Fin (n + 1) → ℤ) (hν : Antitone ν)
    (ε : UnitaryDirection) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent ν i) (hn : signedContent ν j < 0)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε i j))
    (σ₀ σ₁ : LeviCompactType B) :
    let w₀ : (C).Weight := ω (fun k ↦ (ν k : ℂ))
    let w₁ : (C).Weight := ω (fun k ↦ (unfoldedDirectionalWeight ν ε i j k : ℂ))
    ∀
    (hlow : (C).IsLeviLowest (pairCharacterTwist χ (I.selectedLevi h23).inducing)
      (characterTwistLeviType (χ).value σ₀)
      (((I.selectedLevi h23).lowestWeight + (w₀ - I.weight)) + κ))
    (hσ₁ : (characterTwistLeviType (χ).value σ₁).Occurs
      (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (hweight₁ : (C).IsLeviHighestWeight (characterTwistLeviType (χ).value σ₁)
      (((I.selectedLevi h23).lowestWeight + (w₁ - I.weight)) + κ))
    (u : (characterTwistLeviType (χ).value σ₀).isotypic
      (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (v : (characterTwistLeviType (χ).value σ₁).isotypic
      (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0),
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  intro w₀ w₁ hlow hσ₁ hweight₁ u v hopposite
  have hlow₀ := original_commonTwist_lowest_untwist (n + 1) μ hμ hc (C)
    (I.selectedLevi h23).inducing (I.selectedLevi h23).irreducible σ₀
    ((I.selectedLevi h23).lowestWeight + (w₀ - I.weight)) hlow
  have hw₁ := (originalCommonTwist_highestWeight_iff (n + 1) μ hμ hc (C) σ₁
    ((I.selectedLevi h23).lowestWeight + (w₁ - I.weight))).mp hweight₁
  have hdom₀ : (C).compactDominant w₀ :=
    originalCompactDominant_of_antitone (n + 1) μ hμ hc (C) ν hν
  have hd := unfoldedDirectionalWeight_dominant ν hν ε i j hp hn hrows
  have hdom₁ : (C).compactDominant w₁ :=
    originalCompactDominant_of_antitone (n + 1) μ hμ hc (C) _ hd
  have hneighbor : ∀ δ₀ δ₁,
      (D).IsHighestWeight δ₀ w₀ →
      (D).IsHighestWeight δ₁ w₁ → (D).IsNeighbor δ₀ δ₁ := by
    intro δ₀ δ₁ h₀ h₁
    exact original_directional_neighbor hPRV δ₀ δ₁ ν hν ε i j hij hp hn hrows
      h₀ h₁
  have hχ := originalCommonDeterminant_unitary (n + 1) μ hμ hc (C).realAdjoint
  exact first_level_indefinite_of_shifted_character_twist I h23 χ hχ H hH b hb
    σ₀ σ₁ w₀ w₁ hlow₀ hσ₁ hw₁ hdom₀ hdom₁ hneighbor u v hopposite

end ClassicalFPP.SectionFour
