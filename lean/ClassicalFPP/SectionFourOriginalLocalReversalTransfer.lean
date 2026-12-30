import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourOriginalLocalReversalLowest
import ClassicalFPP.SectionFourOriginalLemma42Transfer

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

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
local notation "I" => originalContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlowδ hδ
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ
local notation "κ" => originalCommonDeterminantWeight (n + 1) μ hμ hc (C)
local notation "ω" => originalNativeCompactWeight (n + 1)
local notation "Z" => (I).selectedLevi h23
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)
local notation "c" => signedContent μ

/-- Once the reversed prescribed compact type occurs in the actual
twisted Levi, the explicit integral reversal gives a lowest type of the
same original module. The absolute sites and signed contents are preserved. -/
theorem original_lemma42_local_reversal_of_occurrence
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (τ : LeviCompactType B) (hocc : τ.Occurs (T).coaction) :
    let ν := contentLocalReversedRow c a d k μ
    let wν : (C).Weight := ω (fun i ↦ (ν i : ℂ))
    let wμ : (C).Weight := ω (fun i ↦ (μ i : ℂ))
    (C).IsLeviHighestWeight τ (((Z).lowestWeight + (wν - wμ)) + κ) →
    (C).IsLeviLowest (T) τ (((Z).lowestWeight + (wν - wμ)) + κ) ∧
    (∃ δ' : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
      (D).IsHighestWeight δ' wν ∧ (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ') ∧
    absoluteSites ν = absoluteSites μ ∧ signedContent ν = c ∧ Antitone ν := by
  intro ν wν wμ hhighest
  have hlow := originalSelectedLevi_local_reversal_lowest_of_occurrence (n + 1) μ hμ hc
    (C) (Z) rfl a ha d k hd hk hlocal τ hocc hhighest
  have hsurj : Function.Surjective (characterTwistLeviType (χ).value) :=
    fun σ ↦ ⟨characterTwistLeviType (χ).value⁻¹ σ, characterTwistLeviType_cancel (χ).value σ⟩
  obtain ⟨σ, rfl⟩ := hsurj τ
  have hδ' := original_twisted_lowest_has_ambient_lowest μ hμ hc (C) (I) h23 rfl ν σ hlow
  obtain ⟨θ, hθ, hlowθ⟩ := hδ'
  have hcontents : Antitone c := signedContent_antitone μ hμ
  exact ⟨hlow, ⟨θ, hθ, hlowθ⟩, contentLocalReversedRow_absoluteSites c a d k hcontents ha hd hk μ hlocal,
    contentLocalReversedRow_signedContent c a d k hcontents ha hd hk μ rfl hlocal,
    originalCompactType_highestWeight_antitone θ ν hθ⟩

end ClassicalFPP.SectionFour
