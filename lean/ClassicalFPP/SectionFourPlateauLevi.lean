import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourPlateauBlocks
import ClassicalFPP.SectionFourTrivialAmbient
import ClassicalFPP.SectionFourCentralCutSelected

/-! The Levi cut at the positions retained in the plateau construction. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- Preserve the signed grading outside a symmetric interval. -/
def exteriorGrade (a x : ℝ) : ℝ := if |x| ≤ a then 0 else x

theorem exteriorGrade_monotone (a : ℝ) : Monotone (exteriorGrade a) := by
  intro x y h
  unfold exteriorGrade
  by_cases hx : |x| ≤ a
  · rw [if_pos hx]
    by_cases hy : |y| ≤ a
    · simp only [if_pos hy, le_refl]
    rw [if_neg hy]
    by_contra! hn
    apply hy
    exact abs_le.mpr ⟨(abs_le.mp hx).1.trans h, hn.le.trans ((abs_nonneg x).trans hx)⟩
  rw [if_neg hx]
  by_cases hy : |y| ≤ a
  · rw [if_pos hy]
    by_contra! hn
    apply hx
    exact abs_le.mpr ⟨(neg_nonpos.mpr ((abs_nonneg y).trans hy)).trans hn.le,
      h.trans (abs_le.mp hy).2⟩
  rw [if_neg hy]
  exact h

theorem exteriorGrade_odd (a x : ℝ) : exteriorGrade a (-x) = -exteriorGrade a x := by
  simp only [exteriorGrade, abs_neg]
  split <;> simp

/-- The plateau cut is a coarsening of the central cut. -/
def plateauCutValue (a : ℝ) := exteriorGrade a ∘ centralContentValue

theorem plateauCutValue_monotone (a : ℝ) : Monotone (plateauCutValue a) :=
  (exteriorGrade_monotone a).comp centralContentValue_monotone

theorem plateauCutValue_odd (a : ℝ) (_ha : 0 ≤ a) : ∀ x, plateauCutValue a (-x) = -plateauCutValue a x := by
  intro x
  simp only [plateauCutValue, Function.comp_apply, centralContentValue_odd, exteriorGrade_odd]

theorem plateauCutValue_fixed {a x : ℝ} (hx : plateauCutValue a x ≠ 0) :
    plateauCutValue a x = x ∧ centralContentValue x = x := by
  change exteriorGrade a (centralContentValue x) ≠ 0 at hx
  have h : centralContentValue x ≠ 0 := fun h ↦ hx (by simp [h, exteriorGrade])
  have he := centralContentValue_fixed x h
  refine ⟨?_, he⟩
  change exteriorGrade a (centralContentValue x) = x
  unfold exteriorGrade at hx ⊢
  split_ifs at hx ⊢ <;> first | contradiction | exact he

theorem plateauCutValue_eq_zero {a x : ℝ} (ha : 1 / 2 ≤ a) :
    plateauCutValue a x = 0 ↔ |x| ≤ a := by
  by_cases hc : centralContentValue x = 0
  · have hx := ((centralContentValue_eq_zero x).mp hc).trans ha
    simp [plateauCutValue, hc, exteriorGrade, hx]
  rw [plateauCutValue, Function.comp_apply, centralContentValue_fixed x hc, exteriorGrade]
  split_ifs with hx
  · exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by rw [h,abs_zero]; linarith, fun h ↦ (hx h).elim⟩

private theorem plateauExteriorSites_of_site_gt {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) (i : Fin n)
    (hi : centralRank μ + 2 * p + 1 < (site μ i).natAbs) :
    (site μ i).natAbs ∈ plateauExteriorSites μ p := by
  have hm := site_mem_absoluteSites μ i
  rw [absoluteSites_plateau_decomposition μ hμ hp] at hm
  rcases Multiset.mem_add.mp hm with hm | hm
  · rcases Multiset.mem_add.mp hm with hm | hm
    · rcases Multiset.mem_add.mp hm with hm | hm
      · have := centralSites_bound μ hμ hm
        omega
      · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
        change centralRank μ + 2 * (j.val + 1) = (site μ i).natAbs at hj
        have := j.isLt
        omega
    · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
      have := (retainedNegativeSite_bounds μ hμ p j).2
      rw [hj] at this
      omega
  · exact hm

/-- A cut by absolute content retains exactly the small absolute sites
of the plateau, even when one of the two sets of sites is empty. -/
theorem exists_plateau_content_cut {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ i,
      plateauCutValue a (signedContent μ i) = 0 ↔ (site μ i).natAbs ≤ centralRank μ + 2 * p + 1 := by
  let keep := fun i : Fin n ↦ (site μ i).natAbs ≤ centralRank μ + 2 * p + 1
  let S : Finset ℝ := insert (1 / 2) ((Finset.univ.filter keep).image fun i ↦ |signedContent μ i|)
  have hS : S.Nonempty := ⟨1 / 2, by simp [S]⟩
  have ha := Finset.le_max' S (1 / 2) (by simp [S])
  refine ⟨S.max' hS, le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) ha, ?_⟩
  intro i
  rw [plateauCutValue_eq_zero ha]
  constructor
  · intro hi
    by_contra! hx
    have hex := plateauExteriorSites_of_site_gt μ hμ hp i hx
    have hlt : ∀ t ∈ S, t < |signedContent μ i| := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [abs_signedContent]
        exact plateauExterior_content_gt_half μ hμ hp hex
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
        simp only [abs_signedContent]
        exact plateau_retained_content_lt μ hμ hp (site_mem_absoluteSites μ j)
          (Finset.mem_filter.mp hj).2 hex
    exact (not_lt_of_ge hi) (hlt _ (Finset.max'_mem S hS))
  · intro hi
    exact Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩))

/-- The small absolute sites are exactly the interval on which the
plateau weight is restored. -/
theorem plateau_absSite_le_iff_interval {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) (i : Fin n) :
    (site μ i).natAbs ≤ centralRank μ + 2 * p + 1 ↔
      (positiveIndices μ).card - p ≤ i.val ∧
        i.val < n - (negativeIndices μ).card + retainedNegativeCount μ p := by
  have hPQ := exterior_counts_le μ
  have hp₀ := hp.1
  have hi := i.isLt
  by_cases hx : i.val < (positiveIndices μ).card - p
  · have hb := positive_exterior_site_bound μ hp i hx
    have ha := Int.natCast_natAbs (site μ i)
    rw [abs_of_nonneg (by linarith : 0 ≤ site μ i)] at ha
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  by_cases hP : i.val < (positiveIndices μ).card
  · let j : Fin p := ⟨(positiveIndices μ).card - i.val - 1, by omega⟩
    have hj : plateauIndex μ hp₀ j = i := Fin.ext (by dsimp [plateauIndex, j]; omega)
    have hb := plateau_absSite_value μ hp j
    rw [hj] at hb
    have hj' := j.isLt
    exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  by_cases hQ : i.val < n - (negativeIndices μ).card
  · have hC := (centralIndices_iff_interval μ hμ i).mpr ⟨by omega, hQ⟩
    have hb := centralSites_bound μ hμ
      (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr hC, rfl⟩)
    exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  · let j : Fin (negativeIndices μ).card := ⟨i.val - (n - (negativeIndices μ).card), by omega⟩
    have hj : negativeIndex μ j = i := Fin.ext (by dsimp [negativeIndex, j]; omega)
    have he := monotone_prefix_card_iff (negativeSite μ) (negativeSite_monotone μ hμ)
      (centralRank μ + 2 * p + 1) j
    change (site μ (negativeIndex μ j)).natAbs ≤ _ ↔ j.val < retainedNegativeCount μ p at he
    rw [hj] at he
    rw [he]
    dsimp [j]
    omega

/-- The zero axes of the plateau grading are the retained interval. -/
theorem plateauCut_zero_axes {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) (a : ℝ)
    (ha : ∀ i, plateauCutValue a (signedContent μ i) = 0 ↔
      (site μ i).natAbs ≤ centralRank μ + 2 * p + 1) :
    contentLevelIndexSet (plateauCutValue a ∘ signedContent μ) 0 =
      Finset.univ.map (plateauInterval μ hp) := by
  have hPQ := exterior_counts_le μ
  have hp₀ := hp.1
  ext i
  simp only [contentLevelIndexSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp_apply, ha, plateau_absSite_le_iff_interval μ hμ hp, Finset.mem_map]
  constructor
  · rintro ⟨h₁, h₂⟩
    let j : Fin (p + centralRank μ + retainedNegativeCount μ p) :=
      ⟨i.val - ((positiveIndices μ).card - p), by unfold centralRank; omega⟩
    exact ⟨j, Fin.ext (by dsimp [j, plateauInterval]; omega)⟩
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    dsimp [plateauInterval]
    unfold centralRank at hj
    omega

/-- For a proper plateau cut, the selected inducing module has an actual
symplectic tensor factor on the retained positions. -/
theorem plateauCut_selected_factors_exist {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (a : ℝ) (ha : 0 ≤ a) (hc : plateauCutValue a ∘ signedContent μ ≠ 0)
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate) :
    let F := plateauCutValue a
    let c := F ∘ signedContent μ
    let C := contentTransformBottomLayerCartan n μ hμ F (plateauCutValue_monotone a)
      (plateauCutValue_odd a ha) hc
    let I := contentTransformBottomLayerInput n μ hμ F (plateauCutValue_monotone a)
      (plateauCutValue_odd a ha) hc X δ hX hlow hw
    let Z := I.selectedLevi h23
    Nonempty (LeviTensorFactors c (zeroContentProductAxes c)
      (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
      ((contentTransformParabolic n μ hμ F (plateauCutValue_monotone a)
        (plateauCutValue_odd a ha) hc).leviPairConjugation C.realAdjoint) Z.inducing) := by
  intro F c C I Z
  obtain ⟨b, hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H, hH⟩
  exact originalAdaptedLevi_factors_exist μ hμ c hc
    (originalContentTransform_adapted n μ hμ F (plateauCutValue_monotone a) (plateauCutValue_odd a ha))
    (zeroContentProductAxes c) _ (zeroContentProductAxes_abs_disjoint c) C.realAdjoint
    Z.inducing Z.irreducible (Z.inducing.admissible Z.harishChandra) b hb

end ClassicalFPP.SectionFour
