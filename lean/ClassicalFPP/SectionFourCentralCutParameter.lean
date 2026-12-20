import ClassicalFPP.SectionFourCentralSelectedWeight
import ClassicalFPP.SectionFourZeroFactorParameterCoordinates

/-! Restriction of the native parameter to the actual central factor. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ)
local notation "c" => centralContentValue ∘ signedContent μ

/-- The zero axes of the coarse grading are exactly the retained central
interval in the original defining coordinates. -/
theorem centralContentValue_zero_set : contentLevelIndexSet c 0 = centralIndices μ := by
  ext a
  simp only [contentLevelIndexSet, centralIndices, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply, centralContentValue, abs_le]
  split_ifs with hp hn
  · constructor
    · intro h; norm_num at h
    · intro h; exact (not_lt_of_ge h.2 hp).elim
  · constructor
    · intro h; norm_num at h
    · intro h; linarith [h.1]
  · exact ⟨fun _ ↦ ⟨by simpa only [neg_div] using le_of_not_gt hn, le_of_not_gt hp⟩,
      fun _ ↦ rfl⟩

theorem centralContentValue_zero_card : (contentLevelIndexSet c 0).card = centralRank μ := by
  rw [centralContentValue_zero_set]
  change (centralIndices μ).card = n - (positiveIndices μ).card - (negativeIndices μ).card
  rw [← centralSites_card μ]
  simp only [centralSites, Multiset.card_map, Finset.card_def]

/-- The increasing enumeration of the zero factor gives the same
indices as the central interval of Lemma 4.4. -/
theorem centralContentValue_zero_axis (hμ : Antitone μ) (a : Fin (centralRank μ)) :
    contentLevelIndex c 0 (Fin.cast (centralContentValue_zero_card μ).symm a) =
      centralIndex μ a := by
  let w := centralContentValue_zero_card μ
  let f : Fin (contentLevelIndexSet c 0).card → Fin n := fun i ↦ centralIndex μ (Fin.cast w i)
  have hf (i : Fin (contentLevelIndexSet c 0).card) : f i ∈ contentLevelIndexSet c 0 := by
    rw [centralContentValue_zero_set]
    exact centralIndex_mem μ hμ (Fin.cast w i)
  have hm : StrictMono f := by
    intro i k hik
    change (positiveIndices μ).card + i.val < (positiveIndices μ).card + k.val
    exact Nat.add_lt_add_left hik _
  have h := Finset.orderEmbOfFin_unique rfl hf hm
  simpa only [contentLevelIndex, f, w, Fin.cast_cast, Fin.cast_eq_self] using
    (congrFun h (Fin.cast w.symm a)).symm

/-- The actual Cartan restriction of a native parameter keeps exactly
the coordinates in the central interval, with their original indexing. -/
theorem centralContentFactorParameter_coordinates (hμ : Antitone μ)
    (ψ : Module.Dual ℂ (originalNativeFullCartan n)) (a : Fin (centralRank μ)) :
    (originalNativeFullWeightBasis _).repr (zeroFactorFullParameter c ψ)
        (Fin.cast (centralContentValue_zero_card μ).symm a) =
      (originalNativeFullWeightBasis n).repr ψ (centralIndex μ a) := by
  rw [zeroFactorFullParameter_coordinates, centralContentValue_zero_axis μ hμ]

/-- On the original central factor, restriction of a normalized
coarse-Levi parameter agrees with restriction of the restored ambient
parameter, because the coarse nilradical half-sum vanishes on this factor. -/
theorem centralContentFactorParameter_restored (hμ : Antitone μ) (hc : c ≠ 0)
    (ψ : Module.Dual ℂ (originalNativeFullCartan n)) :
    zeroFactorFullParameter c (ψ + (show Module.Dual ℂ (originalNativeFullCartan n) from
      (centralContentParabolic n μ hμ hc).rhoU)) =
      zeroFactorFullParameter c ψ := by
  apply (originalNativeFullWeightBasis _).repr.injective
  ext j
  simp only [zeroFactorFullParameter_coordinates, map_add, Finsupp.add_apply]
  rw [add_eq_left]
  rw [originalNativeFullWeightBasis_repr_compact]
  exact originalAdaptedGrading_rhoU_zero_coordinate n μ hμ c hc
    (originalContentTransform_adapted n μ hμ centralContentValue centralContentValue_monotone
      centralContentValue_odd) _ (contentLevelIndex_level _ _ j)

end ClassicalFPP.SectionFour
