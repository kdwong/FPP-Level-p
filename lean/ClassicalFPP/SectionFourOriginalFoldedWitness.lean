import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalShiftedTransfer

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ
local notation "ω" => originalNativeCompactWeight (n + 1)

variable (C : BottomLayerCartan (originalNativeCompactWeightData (n + 1))
  (originalContentParabolic (n + 1) μ hμ hc))
local notation "κ" => originalCommonDeterminantWeight (n + 1) μ hμ hc C

variable {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair}

/-- The folded coordinates of any ambient weight variation on the
nonzero-content axes, with the original Levi and its parabolic fixed. -/
theorem originalSelectedLevi_twisted_folded_shifted_coordinates
    (lambdaA : C.Weight)
    (Z : ABPTV.CorrespondingLeviDatum C X (ω (fun i ↦ (μ i : ℂ))) lambdaA)
    (ν : Fin (n + 1) → ℤ) (i : Fin (n + 1)) (hi : signedContent μ i ≠ 0) :
    let w₀ : C.Weight := ω (fun j ↦ (μ j : ℂ))
    let w₁ : C.Weight := ω (fun j ↦ (ν j : ℂ))
    let ζ : C.Weight := (Z.lowestWeight + (w₁ - w₀)) + κ
    (if originalFoldedRow μ i then originalNativeCompactWeightCoordinates (n + 1) ζ i
      else -originalNativeCompactWeightCoordinates (n + 1) ζ i) =
      (foldedUnitaryLeviWeightCoordinate (originalFoldedRow μ) (signedContent μ) ν i : ℂ) := by
  intro w₀ w₁ ζ
  have hζ : ζ = (Z.lowestWeight + κ) + (w₁ - w₀) := add_right_comm _ _ _
  rw [hζ]
  have h := originalSelectedLevi_twisted_folded_coordinates (n + 1) μ hμ hc X C lambdaA Z i hi
  rw [map_add, map_sub]
  have h₀ : originalNativeCompactWeightCoordinates (n + 1) w₀ i = (μ i : ℂ) :=
    congrFun (originalNativeCompactWeight_coordinates (n + 1) _) i
  have h₁ : originalNativeCompactWeightCoordinates (n + 1) w₁ i = (ν i : ℂ) :=
    congrFun (originalNativeCompactWeight_coordinates (n + 1) _) i
  simp only [Pi.add_apply, Pi.sub_apply, h₀, h₁]
  cases hr : originalFoldedRow μ i
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [neg_add, h]
    simp only [foldedUnitaryLeviWeightCoordinate, hr, Bool.false_eq_true, ↓reduceIte,
      Int.cast_add, Int.cast_neg]
    ring
  · simp only [hr, ↓reduceIte] at h ⊢
    rw [h]
    simp only [foldedUnitaryLeviWeightCoordinate, hr, ↓reduceIte,
      Int.cast_add, Int.cast_sub]
    ring

/-- The actual twisted selected Levi module has a nondegenerate invariant
Hermitian form whenever the original module does. -/
theorem originalSelectedLevi_exists_twisted_form
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (P))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate) :
    ∃ b : (pairCharacterTwist χ (I.selectedLevi h23).inducing).InvariantHermitianForm
      ((Q).leviPairConjugation C.realAdjoint), b.toForm.Nondegenerate := by
  obtain ⟨b, hb⟩ := (ABPTV.BottomLayerInput.selectedLevi_hermiticity I h23).mp ⟨H, hH⟩
  exact ⟨pairCharacterTwistForm χ _ (originalCommonDeterminant_unitary (n + 1) μ hμ hc
    C.realAdjoint) (I.selectedLevi h23).inducing b, hb⟩

/-- Directional transfer for arbitrary irreducible rational compact types
of the actual twisted selected Levi module. A shift is tested relative to
any of its lowest types, and the two signs imply the shifted occurrence.
The conclusion concerns the same original ambient representation. -/
theorem original_folded_compact_witness_indefinite
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (P))
    (hPRV : OriginalRationalTensorOccurrenceStatement n)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (pairCharacterTwist χ (I.selectedLevi h23).inducing).InvariantHermitianForm
      ((Q).leviPairConjugation C.realAdjoint)) (hb : b.toForm.Nondegenerate)
    (ν : Fin (n + 1) → ℤ) (hν : Antitone ν)
    (ε : UnitaryDirection) (i j : Fin (n + 1))
    (hp : 0 < signedContent ν i) (hn : signedContent ν j < 0)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε i j))
    (τ₀ τ₁ : LeviCompactType B) :
    let T := pairCharacterTwist χ (I.selectedLevi h23).inducing
    let ξ : C.Weight := (I.selectedLevi h23).lowestWeight
    let w₀ : C.Weight := ω (fun k ↦ (ν k : ℂ))
    let w₁ : C.Weight := ω (fun k ↦ (unfoldedDirectionalWeight ν ε i j k : ℂ))
    C.IsLeviLowest T τ₀ ((ξ + (w₀ - I.weight)) + κ) →
    C.IsLeviHighestWeight τ₁ ((ξ + (w₁ - I.weight)) + κ) →
    ∀ (u : τ₀.isotypic T.coaction) (v : τ₁.isotypic T.coaction),
      (b.toForm u u).re * (b.toForm v v).re < 0 →
      (match ε with
      | .plus => IsHorizontalTwoStrip ν (unfoldedDirectionalWeight ν ε i j)
      | .minus => IsHorizontalTwoStrip (unfoldedDirectionalWeight ν ε i j) ν) ∧
      IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  intro T ξ w₀ w₁ hlow hτ₁ u v hopposite
  have hij : i < j := by
    by_contra! hji
    linarith [shiftedSites_antitone ν hν hji, site_pos_of_signedContent_pos ν i hp,
      site_neg_of_signedContent_neg ν j hn]
  have hv : (v : T.V) ≠ 0 := by
    intro hz
    have hzero : (b.toForm (v : T.V) (v : T.V)).re = 0 := by
      simp only [hz, map_zero, Complex.zero_re]
    rw [hzero, mul_zero] at hopposite
    exact (lt_irrefl _ hopposite)
  have hocc := leviType_occurs_of_mem_isotypic τ₁ T.coaction v.property hv
  have surj : Function.Surjective (characterTwistLeviType (χ).value) :=
    fun τ ↦ ⟨characterTwistLeviType (χ).value⁻¹ τ, characterTwistLeviType_cancel (χ).value τ⟩
  obtain ⟨σ₀, rfl⟩ := surj τ₀
  obtain ⟨σ₁, rfl⟩ := surj τ₁
  refine ⟨?_, ?_⟩
  · cases ε
    · exact raisedPair_horizontal_of_outer_rows ν hν i j hij hp hn hrows
    · exact loweredPair_horizontal_of_outer_rows ν hν i j hij hp hn hrows
  · exact original_shifted_directional_first_level_indefinite μ hμ hc C I h23
      hPRV H hH b hb ν hν ε i j hij hp hn hrows σ₀ σ₁ hlow hocc hτ₁ u v hopposite

end ClassicalFPP.SectionFour
