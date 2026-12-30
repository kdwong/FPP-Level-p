import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalPieri
import ClassicalFPP.SectionFourSelectedTwistTransfer
import ClassicalFPP.SectionFourOriginalCommonTwist
import ClassicalFPP.SectionFourOriginalTwistHighestWeight

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

def unfoldedDirectionalWeight {n : ℕ} (μ : Fin n → ℤ)
    (ε : UnitaryDirection) (i j : Fin n) : Fin n → ℤ :=
  match ε with
  | .plus => raisedPair μ i j
  | .minus => loweredPair μ i j

variable {n : ℕ}
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "ω" => originalNativeCompactWeight (n + 1)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
def originalDirectionalShift (μ : Fin (n + 1) → ℤ) (ε : UnitaryDirection)
    (i j : Fin (n + 1)) : Module.Dual ℂ (D).h :=
  ω (fun k ↦ (unfoldedDirectionalWeight μ ε i j k : ℂ)) - ω (fun k ↦ (μ k : ℂ))

theorem unfoldedDirectionalWeight_dominant
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (ε : UnitaryDirection) (i j : Fin (n + 1))
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε i j)) :
    Antitone (unfoldedDirectionalWeight μ ε i j) := by
  cases ε with
  | plus => exact raisedPair_dominant_of_outer_rows μ hμ i j hp hn hrows
  | minus => exact loweredPair_dominant_of_outer_rows μ hμ i j hp hn hrows

theorem original_directional_neighbor
    (hPRV : OriginalRationalTensorOccurrenceStatement n)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (ε : UnitaryDirection) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε i j))
    (hδ : (D).IsHighestWeight δ (ω (fun k ↦ (μ k : ℂ))))
    (hτ : (D).IsHighestWeight τ
      (ω (fun k ↦ (unfoldedDirectionalWeight μ ε i j k : ℂ)))) :
    (D).IsNeighbor δ τ := by
  have hd := unfoldedDirectionalWeight_dominant μ hμ ε i j hp hn hrows
  cases ε with
  | plus =>
    exact original_raisedPair_neighbor hPRV δ τ μ hμ i j hij
      (raisedPair_changed_rows_strict μ hμ i j hij hp hn hd) hd hδ hτ
  | minus =>
    exact original_loweredPair_neighbor hPRV δ τ μ hμ i j hij
      (loweredPair_changed_rows_strict μ hμ i j hij hp hn hd) hd hδ hτ

variable (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic (n + 1) μ hμ hc
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ

/-- The original directional signature transfer, relative to the supplied
Theorem 2.3 and the quoted general tensor-product multiplicity theorem.
The outer row inequalities imply ambient dominance and the first-level
occurrence; neither is an additional assumption. The ambient compact
type is supplied by 2.3 itself. The common determinant character on all
positive-content factors is constructed and its unitarity is proved. -/
theorem original_directional_first_level_indefinite
    (C : BottomLayerCartan (D) (Q))
    {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair}
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (P))
    (hPRV : OriginalRationalTensorOccurrenceStatement n)
    (hI : I.weight = ω (fun k ↦ (μ k : ℂ)))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (pairCharacterTwist χ (I.selectedLevi h23).inducing).InvariantHermitianForm
      ((Q).leviPairConjugation C.realAdjoint))
    (hb : b.toForm.Nondegenerate)
    (ε : UnitaryDirection) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε i j))
    (σ : LeviCompactType B)
    (hσ : (characterTwistLeviType (χ).value σ).Occurs
      (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (hσtwisted : C.IsLeviHighestWeight (characterTwistLeviType (χ).value σ)
      ((I.selectedLevi h23).lowestWeight + originalCommonDeterminantWeight (n + 1) μ hμ hc C +
        originalDirectionalShift μ ε i j))
    (u : (characterTwistLeviType (χ).value (I.selectedLevi h23).lowestType).isotypic
      (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (v : (characterTwistLeviType (χ).value σ).isotypic
      (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  let Δ := originalDirectionalShift μ ε i j
  have hΔ : I.weight + Δ = ω (fun k ↦ (unfoldedDirectionalWeight μ ε i j k : ℂ)) := by
    rw [hI]
    change ω (fun k ↦ (μ k : ℂ)) +
      (ω (fun k ↦ (unfoldedDirectionalWeight μ ε i j k : ℂ)) - ω (fun k ↦ (μ k : ℂ))) = _
    abel
  have hσweight : C.IsLeviHighestWeight σ ((I.selectedLevi h23).lowestWeight + Δ) := by
    apply (originalCommonTwist_highestWeight_iff (n + 1) μ hμ hc C σ
      ((I.selectedLevi h23).lowestWeight + Δ)).mp
    have he : (I.selectedLevi h23).lowestWeight +
        originalCommonDeterminantWeight (n + 1) μ hμ hc C + Δ =
      ((I.selectedLevi h23).lowestWeight + Δ) +
        originalCommonDeterminantWeight (n + 1) μ hμ hc C := add_right_comm _ _ _
    exact he ▸ hσtwisted
  have hχ := originalCommonDeterminant_unitary (n + 1) μ hμ hc C.realAdjoint
  have hd := unfoldedDirectionalWeight_dominant μ hμ ε i j hp hn hrows
  have hdom : C.compactDominant (I.weight + Δ) := by
    rw [hΔ]
    exact originalCompactDominant_of_antitone (n + 1) μ hμ hc C _ hd
  let b₀ := pairCharacterUntwistForm χ ((Q).leviPairConjugation C.realAdjoint) hχ
    (I.selectedLevi h23).inducing b
  have hocc := (characterTwistLeviType_occurs_iff (χ).value σ
    (I.selectedLevi h23).inducing.coaction).mp (by
      rw [← pairCharacterTwist_coaction χ (I.selectedLevi h23).inducing]
      exact hσ)
  obtain ⟨_, _, comparison⟩ := I.selectedLevi_signatures h23 H b₀ hH hb
  obtain ⟨τ, hτ, _⟩ := (comparison σ Δ hocc hσweight hdom).1
  have hneighbor := original_directional_neighbor hPRV I.lowestType τ μ hμ ε i j hij hp hn
    hrows (hI ▸ I.highest) (hΔ ▸ hτ)
  exact first_level_indefinite_of_selected_character_twist I h23 χ hχ H hH b hb σ τ Δ
    hσ hσweight hdom hτ hneighbor u v hopposite

end ClassicalFPP.SectionFour
