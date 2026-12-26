import ClassicalFPP.SectionFourReversalTransport
import ClassicalFPP.SectionFourOriginalHighestDominance

/-! Lowest-type and signature transfer for reversals in the same original
symplectic representation. The general tensor-occurrence theorem remains
an explicit argument until its proof is supplied. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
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
local notation "κ" => (originalCommonDeterminantWeight (n + 1) μ hμ hc (C) : (C).Weight)
local notation "ω" => (originalNativeCompactWeight (n + 1) :
  (Fin (n + 1) → ℂ) → (C).Weight)

/-- Every lowest compact type of the actual common determinant twist
gives a lowest type of the same original representation. The Cartan
and parabolic are those of the original signed-content parameter. -/
theorem original_twisted_lowest_has_ambient_lowest
    {V : Type} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction (P) V}
    (I : BottomLayerInput (C) X) (h23 : Theorem23Statement (P))
    (hI : I.weight = ω (fun k ↦ (μ k : ℂ)))
    (ν : Fin (n + 1) → ℤ) (σ : LeviCompactType B) :
    let w₀ : (C).Weight := ω (fun k ↦ (μ k : ℂ))
    let w₁ : (C).Weight := ω (fun k ↦ (ν k : ℂ))
    ∀ (hlow : (C).IsLeviLowest (pairCharacterTwist χ (I.selectedLevi h23).inducing)
      (characterTwistLeviType (χ).value σ)
      (((I.selectedLevi h23).lowestWeight + (w₁ - w₀)) + κ)),
      ∃ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
      (D).IsHighestWeight τ (ω (fun k ↦ (ν k : ℂ))) ∧
      (D).IsLowest X.compactAction τ := by
  intro w₀ w₁ hlow
  have hl := original_commonTwist_lowest_untwist (n + 1) μ hμ hc (C)
    (I.selectedLevi h23).inducing (I.selectedLevi h23).irreducible σ ((I.selectedLevi h23).lowestWeight + (w₁ - w₀)) hlow
  obtain ⟨τ, hτ, hlτ, _⟩ := (I.selectedLevi h23).lowest_correspondence σ _ hl
  have hs : (I.selectedLevi h23).lowestWeight + (w₁ - w₀) + (C).noncompactShift = w₁ := by
    have hw : w₀ = (I.selectedLevi h23).lowestWeight + (C).noncompactShift := hI.symm.trans (I.selectedLevi h23).weight_shift
    rw [hw]
    abel
  refine ⟨τ, ?_, hlτ⟩
  change (D).IsHighestWeight τ w₁
  rw [← hs]
  exact hτ

/-- The reversed prescribed type, when lowest in the actual determinant
twist, belongs to the same original representation. The absolute sites,
the signed contents and the original compact norm are all retained. -/
theorem original_reversed_lowest_and_sites
    {V : Type} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction (P) V}
    (I : BottomLayerInput (C) X) (h23 : Theorem23Statement (P))
    (hI : I.weight = ω (fun k ↦ (μ k : ℂ)))
    (π : Equiv.Perm (Fin (n + 1)))
    (hπ : ∀ i, π i ≠ i → signedContent μ (π i) = -signedContent μ i)
    (σ : LeviCompactType B) :
    let w₀ : (C).Weight := ω (fun k ↦ (μ k : ℂ))
    let w₁ : (C).Weight := ω (fun k ↦ (pairedSiteReversal μ π k : ℂ))
    ∀ (hlow : (C).IsLeviLowest (pairCharacterTwist χ (I.selectedLevi h23).inducing)
      (characterTwistLeviType (χ).value σ)
      (((I.selectedLevi h23).lowestWeight + (w₁ - w₀)) + κ)),
    (∃ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
      (D).IsHighestWeight τ (ω (fun k ↦ (pairedSiteReversal μ π k : ℂ))) ∧
      (D).IsLowest X.compactAction τ) ∧
    absoluteSites (pairedSiteReversal μ π) = absoluteSites μ ∧
    signedContent (pairedSiteReversal μ π) = signedContent μ ∧
    (D).cost (ω (fun k ↦ (pairedSiteReversal μ π k : ℂ))) =
      (D).cost (ω (fun k ↦ (μ k : ℂ))) := by
  intro w₀ w₁ hlow
  have habs := pairedSiteReversal_absoluteSites μ π
  exact ⟨original_twisted_lowest_has_ambient_lowest μ hμ hc (C) I h23 hI
    (pairedSiteReversal μ π) σ hlow, habs,
    pairedSiteReversal_signedContent_eq μ π hπ,
    originalNativeCompact_cost_eq_of_absoluteSites (n + 1) _ _ habs⟩

/-- A reversed directional witness transfers within the original
representation. Its signs are tested against the original contents;
the equality of contents supplies the reversed signs. -/
theorem original_reversed_directional_first_level_indefinite
    {V : Type} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction (P) V}
    (I : BottomLayerInput (C) X) (h23 : Theorem23Statement (P))
    (hI : I.weight = ω (fun k ↦ (μ k : ℂ)))
    (hPRV : OriginalRationalTensorOccurrenceStatement n)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (b : (pairCharacterTwist χ (I.selectedLevi h23).inducing).InvariantHermitianForm ((Q).leviPairConjugation (C).realAdjoint))
    (hb : b.toForm.Nondegenerate)
    (π : Equiv.Perm (Fin (n + 1)))
    (hπ : ∀ i, π i ≠ i → signedContent μ (π i) = -signedContent μ i)
    (ε : UnitaryDirection) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant (pairedSiteReversal μ π)
      (unfoldedDirectionalWeight (pairedSiteReversal μ π) ε i j))
    (σ₀ σ₁ : LeviCompactType B) :
    let ν := pairedSiteReversal μ π
    let w₀ : (C).Weight := ω (fun k ↦ (ν k : ℂ))
    let w₁ : (C).Weight := ω (fun k ↦ (unfoldedDirectionalWeight ν ε i j k : ℂ))
    ∀
    (hlow : (C).IsLeviLowest (pairCharacterTwist χ (I.selectedLevi h23).inducing) (characterTwistLeviType (χ).value σ₀)
      (((I.selectedLevi h23).lowestWeight + (w₀ - I.weight)) + κ))
    (hσ₁ : (characterTwistLeviType (χ).value σ₁).Occurs (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (hweight₁ : (C).IsLeviHighestWeight (characterTwistLeviType (χ).value σ₁)
      (((I.selectedLevi h23).lowestWeight + (w₁ - I.weight)) + κ))
    (u : (characterTwistLeviType (χ).value σ₀).isotypic (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (v : (characterTwistLeviType (χ).value σ₁).isotypic (pairCharacterTwist χ (I.selectedLevi h23).inducing).coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0),
      Antitone (unfoldedDirectionalWeight ν ε i j) ∧
      (match ε with
       | .plus => IsHorizontalTwoStrip ν (unfoldedDirectionalWeight ν ε i j)
       | .minus => IsHorizontalTwoStrip (unfoldedDirectionalWeight ν ε i j) ν) ∧
      (∀ a : Fin n, signedContent ν a.castSucc - signedContent ν a.succ ≤
        (ν a.castSucc : ℝ) - ν a.succ + 1) ∧
      IndefiniteOn H.toForm (X.firstNoncompactLevel (D)) := by
  intro ν w₀ w₁ hlow hσ₁ hweight₁ u v hopposite
  let wμ : (C).Weight := ω (fun k ↦ (μ k : ℂ))
  have hew : (I.selectedLevi h23).lowestWeight + (w₀ - I.weight) + κ =
      (I.selectedLevi h23).lowestWeight + (w₀ - wμ) + κ :=
    congrArg (fun η : (C).Weight ↦
      (I.selectedLevi h23).lowestWeight + (w₀ - η) + κ) hI
  have hlow₀ : (C).IsLeviLowest (pairCharacterTwist χ (I.selectedLevi h23).inducing)
      (characterTwistLeviType (χ).value σ₀)
      ((I.selectedLevi h23).lowestWeight + (w₀ - wμ) + κ) := hew ▸ hlow
  obtain ⟨τ₀, hτ₀, _⟩ := original_twisted_lowest_has_ambient_lowest
    μ hμ hc (C) I h23 hI ν σ₀ hlow₀
  have hν : Antitone ν := originalCompactType_highestWeight_antitone τ₀ ν hτ₀
  have he : signedContent ν = signedContent μ := pairedSiteReversal_signedContent_eq μ π hπ
  have hp' : 0 < signedContent ν i := by rw [he]; exact hp
  have hn' : signedContent ν j < 0 := by rw [he]; exact hn
  have hstrip : match ε with
      | .plus => IsHorizontalTwoStrip ν (unfoldedDirectionalWeight ν ε i j)
      | .minus => IsHorizontalTwoStrip (unfoldedDirectionalWeight ν ε i j) ν := by
    cases ε with
    | plus => exact raisedPair_horizontal_of_outer_rows ν hν i j hij hp' hn' hrows
    | minus => exact loweredPair_horizontal_of_outer_rows ν hν i j hij hp' hn' hrows
  exact ⟨unfoldedDirectionalWeight_dominant ν hν ε i j hp' hn' hrows,
    hstrip, adjacent_content_bound ν hν,
    original_shifted_directional_first_level_indefinite μ hμ hc (C) I h23 hPRV
      H hH b hb ν hν ε i j hij hp' hn' hrows σ₀ σ₁
      hlow hσ₁ hweight₁ u v hopposite⟩

end ClassicalFPP.SectionFour
