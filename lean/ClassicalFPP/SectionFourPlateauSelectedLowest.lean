import AlgebraicFPP.Symplectic.LowestForType
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourPlateauSelectedWeight
import ClassicalFPP.SectionFourZeroFactorLowest

/-! The actual lowest compact type on the enlarged plateau. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 670000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section Coordinates

variable {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) (a : ℝ)
    (hcut : ∀ i, plateauCutValue a (signedContent μ i) = 0 ↔
      (site μ i).natAbs ≤ centralRank μ + 2 * p + 1)

local notation "c" => plateauCutValue a ∘ signedContent μ
local notation "N" => p + centralRank μ + retainedNegativeCount μ p
local notation "r" => (contentLevelIndexSet c 0).card

include hμ hp hcut in
theorem plateauCut_zero_card : r = N := by
  rw [plateauCut_zero_axes μ hμ hp a hcut]
  simp

include hμ hp hcut in
/-- The order on the zero axes is the order inherited from the plateau interval. -/
theorem plateauCut_zero_index (i : Fin r) :
    contentLevelIndex c 0 i = plateauInterval μ hp (Fin.cast (plateauCut_zero_card μ hμ hp a hcut) i) := by
  let f : Fin r → Fin n := fun j ↦
    plateauInterval μ hp (Fin.cast (plateauCut_zero_card μ hμ hp a hcut) j)
  have hf (j : Fin r) : f j ∈ contentLevelIndexSet c 0 := by
    rw [plateauCut_zero_axes μ hμ hp a hcut]
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hmono : StrictMono f := by
    intro j k hjk
    exact Nat.add_lt_add_left hjk _
  have he := Finset.orderEmbOfFin_unique rfl hf hmono
  exact (congrFun he i).symm

end Coordinates

/-- If the plateau cut is the whole group, the interval contains every
coordinate and the determinant shift is zero. -/
theorem plateauCut_whole_counts {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) (a : ℝ)
    (hcut : ∀ i, plateauCutValue a (signedContent μ i) = 0 ↔
      (site μ i).natAbs ≤ centralRank μ + 2 * p + 1)
    (hc : plateauCutValue a ∘ signedContent μ = 0) :
    (positiveIndices μ).card = p ∧ (negativeIndices μ).card = retainedNegativeCount μ p := by
  have hPQ := exterior_counts_le μ
  have hp₀ := hp.1
  have hq := retainedNegativeCount_le μ p
  have keep (i : Fin n) :=
    (plateau_absSite_le_iff_interval μ hμ hp i).mp ((hcut i).mp (congrFun hc i))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · omega
  · have h₀ := keep ⟨0, hn⟩
    have h₁ := keep ⟨n - 1, by omega⟩
    dsimp at h₀ h₁
    omega

/-- In the whole-group case the enlarged weight is the original weight. -/
theorem plateauCut_whole_enlarged_weight {n p s j b : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ i : Fin (centralRank μ), centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (a : ℝ) (hcut : ∀ i, plateauCutValue a (signedContent μ i) = 0 ↔
      (site μ i).natAbs ≤ centralRank μ + 2 * p + 1)
    (hc : plateauCutValue a ∘ signedContent μ = 0) :
    let q := retainedNegativeCount μ p
    let m := p - q
    ∃ u : EnlargedCompactWeight.Coordinates (s + q) j b m ≃ Fin n,
      ∀ i, μ (u i) = (EnlargedCompactWeight.original (j := j) (b := b) (m := m)
        ((m : ℤ) + 1) (enlargedPlaneDegrees μ p s)).row i := by
  obtain ⟨hP, hQ⟩ := plateauCut_whole_counts μ hμ hp a hcut hc
  obtain ⟨u, hu⟩ := plateau_exists_enlarged_weight μ hμ hp hlen hform
  have hPQ := exterior_counts_le μ
  have hq := retainedNegativeCount_le_plateau μ hμ p
  have hrank : p + centralRank μ + retainedNegativeCount μ p = n := by
    unfold centralRank
    omega
  have hshift : (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
      (p - retainedNegativeCount μ p : ℕ)) = 0 := by omega
  refine ⟨u.trans (finCongr hrank), fun i ↦ ?_⟩
  have he (x : Fin (p + centralRank μ + retainedNegativeCount μ p)) :
      plateauInterval μ hp x = Fin.cast hrank x := Fin.ext (by
        change (positiveIndices μ).card - p + x.val = x.val
        omega)
  change μ (Fin.cast hrank (u i)) = _
  simpa only [he, hshift, sub_zero] using hu i

section SelectedFactor

variable {n p s j b : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) (hlen : 2 * s + j + b = centralRank μ)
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
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "F" => plateauCutValue a
local notation "c" => F ∘ signedContent μ
local notation "hm" => plateauCutValue_monotone a
local notation "ho" => plateauCutValue_odd a ha
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hm ho hc
local notation "P" => contentTransformParabolic n μ hμ F hm ho hc
local notation "I" => contentTransformBottomLayerInput n μ hμ F hm ho hc X δ hX hlow hw
local notation "Z" => (I).selectedLevi h23
local notation "e" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "d₀" => c ∘ (e).symm ∘ Sum.inr
local notation "hd₀" => zeroContentProductAxes_zero_grading c
local notation "D₀" => originalNativeCompactWeightData r
local notation "q" => retainedNegativeCount μ p
local notation "m" => p - q
local notation "k" => enlargedPlaneDegrees μ p s
local notation "w" => EnlargedCompactWeight.original (j := j) (b := b) («m» := m) (((m : ℕ) : ℤ) + 1) k

variable (S : LeviTensorFactors (plateauCutValue a ∘ signedContent μ)
  (zeroContentProductAxes (plateauCutValue a ∘ signedContent μ))
  (fun i j hij ↦ zeroContentProductAxes_abs_disjoint _ i j (congrArg abs hij))
  ((contentTransformParabolic n μ hμ (plateauCutValue a) (plateauCutValue_monotone a)
    (plateauCutValue_odd a ha) hc).leviPairConjugation
      (contentTransformBottomLayerCartan n μ hμ (plateauCutValue a)
        (plateauCutValue_monotone a) (plateauCutValue_odd a ha) hc).realAdjoint)
  ((contentTransformBottomLayerInput n μ hμ (plateauCutValue a)
    (plateauCutValue_monotone a) (plateauCutValue_odd a ha) hc X δ hX hlow hw).selectedLevi h23).inducing)

local notation "Y" => zeroGradeObject (d₀) (hd₀) S.W S.W_harishChandra

include hp hcut hlen hform in
/-- The actual symplectic factor of the selected plateau Levi has an
irreducible Harish-Chandra module with a lowest type of the enlarged weight. -/
theorem plateauCut_selected_prescribed_lowest :
    (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).IsIrreducible ∧
      ∃ (τ : CompactType (compactSymplecticCoordinateAlgebra r))
        (u : EnlargedCompactWeight.Coordinates (s + q) j b m ≃ Fin r),
        (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction τ ∧
        (D₀).IsHighestWeight τ
          (originalNativeCompactWeight r (fun i ↦ (((w).row (u.symm i)) : ℂ))) := by
  have hmin := originalAdapted_zeroFactor_lowest (U := S.Y.V) (W := S.W.V)
    n μ hμ c hc (originalContentTransform_adapted n μ hμ F hm ho) (C)
    S.Y.coaction S.W.coaction (Z).inducing S.E S.E_bijective
    (Z).lowestType (Z).lowestWeight (Z).lowest
  refine hmin.elim fun σ hσ ↦ ?_
  have hlow₀ := hσ.2.1
  have hhighest := hσ.2.2
  refine (plateauCut_selected_enlarged_weight μ hμ hp hlen hform a ha hcut hc
    X δ hX hlow hw h23).elim fun u hu ↦ ?_
  let E := u.trans (finCongr (plateauCut_zero_card μ hμ hp a hcut).symm)
  let τ := zeroGradeCompactType (d₀) (hd₀) σ
  refine ⟨zeroGradeObject_irreducible (d₀) (hd₀) S.W S.W_harishChandra S.W_irreducible,
    τ, E, ?_, ?_⟩
  · exact lowest_type_on_zeroGradeObject (d₀) (hd₀) S.W S.W_harishChandra τ hlow₀
  · have hrow : originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (e).symm ∘ Sum.inr =
        fun i : Fin r ↦ (((w).row (E.symm i)) : ℂ) := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, zeroContentProductAxes_zero,
        plateauCut_zero_index μ hμ hp a hcut]
      have hi : u (E.symm i) = Fin.cast (plateauCut_zero_card μ hμ hp a hcut) i := by
        simp [E]
      exact hi ▸ hu (E.symm i)
    rw [← hrow]
    exact hhighest

end SelectedFactor

end ClassicalFPP.SectionFour
