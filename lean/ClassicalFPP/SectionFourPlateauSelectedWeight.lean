import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourPlateauLevi
import ClassicalFPP.SectionFourPlateauWeight
import ClassicalFPP.SectionFourZeroPrescribedWeight

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private theorem plateauCut_counts {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) (a : ℝ) (ha : 0 ≤ a)
    (hcut : ∀ i, plateauCutValue a (signedContent μ i) = 0 ↔
      (site μ i).natAbs ≤ centralRank μ + 2 * p + 1) :
    contentAboveCount (plateauCutValue a ∘ signedContent μ) 0 = (positiveIndices μ).card - p ∧
    contentBelowCount (plateauCutValue a ∘ signedContent μ) 0 =
      (negativeIndices μ).card - retainedNegativeCount μ p := by
  let c := plateauCutValue a ∘ signedContent μ
  let L := (positiveIndices μ).card - p
  let U := n - (negativeIndices μ).card + retainedNegativeCount μ p
  have hPQ := exterior_counts_le μ
  have hq := retainedNegativeCount_le μ p
  have hLU : L ≤ U := by dsimp [L, U]; omega
  have hU : U ≤ n := by
    have hQ : (negativeIndices μ).card ≤ n := by omega
    dsimp [U]
    omega
  have hzero (i : Fin n) : c i = 0 ↔ L ≤ i.val ∧ i.val < U :=
    (hcut i).trans (plateau_absSite_le_iff_interval μ hμ hp i)
  have hpos (i : Fin n) (hi : i.val < L) : 0 < c i := by
    have hcontent : 1 / 2 < signedContent μ i :=
      (upperLevel_card_iff _ (signedContent_antitone μ hμ) _ i).mpr
        (show i.val < (positiveIndices μ).card by dsimp [L] at hi; omega)
    have hn : c i ≠ 0 := fun h ↦ (not_le_of_gt hi) ((hzero i).mp h).1
    change 0 < plateauCutValue a (signedContent μ i)
    change plateauCutValue a (signedContent μ i) ≠ 0 at hn
    rw [(plateauCutValue_fixed hn).1]
    linarith
  have hneg (i : Fin n) (hi : U ≤ i.val) : c i < 0 := by
    have hcontent : signedContent μ i < -1 / 2 :=
      (lowerLevel_card_iff _ (signedContent_antitone μ hμ) _ i).mpr
        (show n - (negativeIndices μ).card ≤ i.val by dsimp [U] at hi; omega)
    have hn : c i ≠ 0 := fun h ↦ (not_lt_of_ge hi) ((hzero i).mp h).2
    change plateauCutValue a (signedContent μ i) < 0
    change plateauCutValue a (signedContent μ i) ≠ 0 at hn
    rw [(plateauCutValue_fixed hn).1]
    linarith
  have hpiff (i : Fin n) : 0 < c i ↔ i.val < L := by
    refine ⟨fun hi ↦ ?_, hpos i⟩
    by_contra! h
    by_cases hu : i.val < U
    · exact hi.ne' ((hzero i).mpr ⟨h, hu⟩)
    · exact (not_lt_of_gt hi) (hneg i (le_of_not_gt hu))
  have hniff (i : Fin n) : c i < 0 ↔ U ≤ i.val := by
    refine ⟨fun hi ↦ ?_, hneg i⟩
    by_contra! h
    by_cases hl : i.val < L
    · exact (not_lt_of_gt hi) (hpos i hl)
    · exact hi.ne ((hzero i).mpr ⟨le_of_not_gt hl, h⟩)
  change contentAboveCount c 0 = L ∧ contentBelowCount c 0 = _
  constructor
  · by_cases hL : L < n
    · let j : Fin n := ⟨L, hL⟩
      have he : Finset.univ.filter (fun i ↦ 0 < c i) = Finset.Iio j := by
        ext i
        simp [hpiff, j, Fin.lt_def]
      rw [contentAboveCount, he, Fin.card_Iio]
    · have he : Finset.univ.filter (fun i ↦ 0 < c i) = Finset.univ := by
        ext i
        have hi := i.isLt
        simp [hpiff, show i.val < L by omega]
      rw [contentAboveCount, he, Finset.card_univ, Fintype.card_fin]
      omega
  · by_cases hUn : U < n
    · let j : Fin n := ⟨U, hUn⟩
      have he : Finset.univ.filter (fun i ↦ c i < 0) = Finset.Ici j := by
        ext i
        simp [hniff, j, Fin.le_def]
      rw [contentBelowCount, he, Fin.card_Ici]
      change n - U = _
      dsimp [U]
      omega
    · have he : Finset.univ.filter (fun i ↦ c i < 0) = ∅ := by
        ext i
        have hi := i.isLt
        simp [hniff, show ¬ U ≤ i.val by omega]
      rw [contentBelowCount, he, Finset.card_empty]
      dsimp [U] at hUn
      omega

/-- The restriction of the selected inducing compact weight to the plateau
interval is the prescribed enlarged weight. -/
theorem plateauCut_selected_enlarged_weight {n p s j b : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ i : Fin (centralRank μ), centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (a : ℝ) (ha : 0 ≤ a)
    (hcut : ∀ i, plateauCutValue a (signedContent μ i) = 0 ↔
      (site μ i).natAbs ≤ centralRank μ + 2 * p + 1)
    (hc : plateauCutValue a ∘ signedContent μ ≠ 0)
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n)) :
    let F := plateauCutValue a
    let I := contentTransformBottomLayerInput n μ hμ F (plateauCutValue_monotone a)
      (plateauCutValue_odd a ha) hc X δ hX hlow hw
    let q := retainedNegativeCount μ p
    let m := p - q
    ∃ e : EnlargedCompactWeight.Coordinates (s + q) j b m ≃
        Fin (p + centralRank μ + q), ∀ x,
      originalNativeCompactWeightCoordinates n (I.selectedLevi h23).lowestWeight
        (plateauInterval μ hp (e x)) =
      ((EnlargedCompactWeight.original (j := j) (b := b) (m := m)
        ((m : ℤ) + 1) (enlargedPlaneDegrees μ p s)).row x : ℂ) := by
  intro F I q m
  let C := contentTransformBottomLayerCartan n μ hμ F (plateauCutValue_monotone a)
    (plateauCutValue_odd a ha) hc
  let Z := I.selectedLevi h23
  have hshift : originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) =
      Z.lowestWeight + C.noncompactShift := Z.weight_shift
  obtain ⟨e, he⟩ := plateau_exists_enlarged_weight μ hμ hp hlen hform
  obtain ⟨hpos, hneg⟩ := plateauCut_counts μ hμ hp a ha hcut
  refine ⟨e, fun x ↦ ?_⟩
  let i : Fin n := plateauInterval μ hp (e x)
  have hi : (F ∘ signedContent μ) i = 0 := by
    have hmem : i ∈ Finset.univ.map (plateauInterval μ hp) :=
      Finset.mem_map.mpr ⟨e x, Finset.mem_univ _, rfl⟩
    rw [← plateauCut_zero_axes μ hμ hp a hcut] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have h := congrArg (fun w : C.Weight ↦ originalNativeCompactWeightCoordinates n w i) hshift
  rw [originalNativeCompactWeight_coordinates, map_add, Pi.add_apply,
    contentTransform_noncompactShift_coordinates n μ hμ F (plateauCutValue_monotone a)
      (plateauCutValue_odd a ha) hc C i,
    symplecticRadicalWeightCoefficient_zero _ i hi, gradingSign_sum_counts, hpos, hneg] at h
  have hq := retainedNegativeCount_le μ p
  have hqp := retainedNegativeCount_le_plateau μ hμ p
  have hcounts : (((positiveIndices μ).card - p : ℕ) : ℤ) -
      ((negativeIndices μ).card - q : ℕ) =
      ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - m := by
    have hp' := hp.1
    dsimp [m, q]
    omega
  rw [hcounts] at h
  rw [← he x]
  push_cast at h ⊢
  exact eq_sub_of_add_eq h.symm

end ClassicalFPP.SectionFour
