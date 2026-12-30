import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFourProposition43Theorem
import ClassicalFPP.SectionFourCentralPartition

/-! The high zero-content line of Proposition 4.3 lies in the central interval. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

variable {m : ℕ} (μ : Fin m → ℤ) (hμ : Antitone μ)

  (X : HC.{0} (splitSymplecticPresentation m).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra m)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation m) X).IsIrreducible)
  (hlow : (originalNativeCompactWeightData m).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation m) X).coaction δ)
  (hweight : (originalNativeCompactWeightData m).IsHighestWeight δ
    (originalNativeCompactWeight m (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair m))

/-- The exponent supplied by Proposition 4.3 belongs to an axis of the
central interval of Lemma 4.4. The selected residual representation,
fine character, real parameter and occurrence are unchanged. -/
theorem proposition43_high_central_line
    (hc : signedContent μ ≠ 0) {ℓ h : ℝ}
    (h43 : Proposition43NonzeroConclusion m μ hμ X δ hX hlow hweight h23 hc ℓ h) :
    let c := signedContent μ
    let Cfine := originalContentBottomLayerCartan m μ hμ hc
    let I₀ : ABPTV.BottomLayerInput Cfine X :=
      originalContentBottomLayerInput m μ hμ hc X δ hX hlow hweight
    let r := (contentLevelIndexSet c 0).card
    let c₂ := c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
    ∃ S : OriginalContentSelectedZeroFactors m μ hμ hc Cfine X I₀ h23,
      ∃ δ₀ : CompactType (compactSymplecticCoordinateAlgebra r),
        (originalNativeCompactWeightData r).IsLowest
          (ABPTV.inCoordinates (splitSymplecticPresentation r) (zeroGradeObject c₂ (zeroContentProductAxes_zero_grading c)
            S.W S.W_harishChandra)).coaction δ₀ ∧
        (originalNativeCompactWeightData r).IsHighestWeight δ₀
          (originalNativeCompactWeight r (fun j ↦ (zeroContentFibreWeight μ j : ℂ))) ∧
        ∃ (γ : Representations.{0} (zeroSignCartanPair r))
          (ν : Module.Dual ℂ (Fin r → ℂ)) (i : Fin r),
          OrdinaryInduction.IsFineAt γ 0 ∧ Module.finrank ℂ γ.V = 1 ∧
          (originalZeroFinePrincipalData r).FineOccurs γ δ₀ ∧
          Representations.IsSubquotient
            (zeroGradeObject c₂ (zeroContentProductAxes_zero_grading c)
              S.W S.W_harishChandra).obj
            ((originalZeroFinePrincipalData r).principal γ ν) ∧
          (∀ j, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν j).im = 0) ∧
          h ≤ |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re| ∧
          contentLevelIndex c 0 i ∈ centralIndices μ := by
  dsimp only
  obtain ⟨S, δ₀, hδ₀, hw₀, γ, ν, i, hγ, hdim, hocc, hsel, hreal, hhigh⟩ := h43.2
  refine ⟨S, δ₀, hδ₀, hw₀, γ, ν, i, hγ, hdim, hocc, hsel, hreal, hhigh, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [contentLevelIndex_level (signedContent μ) 0 i]
  norm_num

private theorem central_index_of_mem (hμ : Antitone μ)
    (i : Fin m) (hi : i ∈ centralIndices μ) :
    ∃ k : Fin (centralRank μ), centralIndex μ k = i := by
  obtain ⟨hl, hu⟩ := (centralIndices_iff_interval μ hμ i).mp hi
  let k : Fin (centralRank μ) := ⟨i.val - (positiveIndices μ).card, by
    dsimp only [centralRank]
    omega⟩
  refine ⟨k, Fin.ext ?_⟩
  change (positiveIndices μ).card + (i.val - (positiveIndices μ).card) = i.val
  omega

/-- The high zero-content line of the same selected residual factor
becomes a zero-content position of the central compact weight. -/
theorem proposition43_central_weight_has_zero_line
    (hc : signedContent μ ≠ 0) {ℓ h : ℝ}
    (h43 : Proposition43NonzeroConclusion m μ hμ X δ hX hlow hweight h23 hc ℓ h) :
    ∃ k : Fin (centralRank μ), signedContent (centralWeight μ) k = 0 := by
  obtain ⟨S, δ₀, hδ₀, hw₀, γ, ν, i, hγ, hdim, hocc, hsel, hreal, hhigh, hcentral⟩ :=
    proposition43_high_central_line μ hμ X δ hX hlow hweight h23 hc h43
  obtain ⟨k, hk⟩ := central_index_of_mem μ hμ _ hcentral
  refine ⟨k, ?_⟩
  rw [centralWeight_signedContent μ hμ, hk]
  exact contentLevelIndex_level (signedContent μ) 0 i

/-- In the central normal form, the sign and trivial lines are
nonempty. The conclusion is invariant under the duality used to fix
the orientation of that normal form. -/
theorem central_normal_form_with_moving_line
    (hc : signedContent μ ≠ 0) {ℓ h : ℝ}
    (h43 : Proposition43NonzeroConclusion m μ hμ X δ hX hlow hweight h23 hc ℓ h) :
    ∃ s j b : ℕ, 2 * s + j + b = centralRank μ ∧ 0 < j + b ∧
      ((∀ i, centralWeight μ i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) ∨
        ∀ i, dualWeight (centralWeight μ) i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) := by
  obtain ⟨k, hk⟩ :=
    proposition43_central_weight_has_zero_line μ hμ X δ hX hlow hweight h23 hc h43
  obtain ⟨s, j, b, hlen, hform⟩ := central_normal_form_of_contents μ hμ
  refine ⟨s, j, b, hlen, ?_, hform⟩
  rcases hform with hf | hf
  · have hz := (central_normal_content_counts (centralWeight μ) hlen hf).2.2
    have hp : 0 < (Finset.univ.filter
        (fun i ↦ signedContent (centralWeight μ) i = 0)).card :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    omega
  · have hkdual : signedContent (dualWeight (centralWeight μ)) k.rev = 0 := by
      rw [dualWeight_signedContent, Fin.rev_rev, hk, neg_zero]
    have hz := (central_normal_content_counts (dualWeight (centralWeight μ)) hlen hf).2.2
    have hp : 0 < (Finset.univ.filter
        (fun i ↦ signedContent (dualWeight (centralWeight μ)) i = 0)).card :=
      Finset.card_pos.mpr ⟨k.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkdual⟩⟩
    omega

/-- Under the hypotheses of Proposition 4.3, the central normal form
contains a sign or trivial line. The high exponent belongs to the
selected residual factor in Proposition 4.3. -/
theorem original_proposition43_central_normal_form_with_moving_line
    (hIrred : ABPTV.GoodRangeSimple (P := originalSymplecticCartanPair m)
      (originalCompact_isLinearlyReductive m))
    (h41 : ∀ r : ℕ, (originalZeroFinePrincipalData r).Proposition41cStatement)
    (hunitary : ∀ hc : signedContent μ ≠ 0,
      Proposition43UnitaryInputs m μ hμ X δ hX hlow hweight (symplecticTheorem23 m) hc)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation m) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation m) (originalNativeCompactWeightData m) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hno : ¬ ABPTV.HasProperWeaklyGood (P := originalSymplecticCartanPair m)
      (originalCompact_isLinearlyReductive m) X)
    (Λ : Module.Dual ℂ (originalNativeFullCartan m))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      ((originalLowestPositiveCartan m μ hμ).centralCharacter Λ))
    (hΛ : ∀ i, ((originalNativeFullWeightBasis m).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ i, |((originalNativeFullWeightBasis m).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis m).repr Λ i).re|)
    (hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis m) Λ)
    (hc : signedContent μ ≠ 0) :
    ∃ s j b : ℕ, 2 * s + j + b = centralRank μ ∧ 0 < j + b ∧
      ((∀ i, centralWeight μ i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) ∨
        ∀ i, dualWeight (centralWeight μ) i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) := by
  have h43 := original_proposition43 m μ hμ X δ hX hlow hweight
    hIrred h41 hunitary H hH hpos hno Λ hχ hΛ hℓ hwidth hgap hocc
  exact central_normal_form_with_moving_line μ hμ X δ hX hlow hweight (symplecticTheorem23 m) hc (h43.2 hc)

end ClassicalFPP.SectionFour
