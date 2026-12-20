import ClassicalFPP.SectionFourContentTransformSelectedWeights
import ClassicalFPP.SectionFourGradedCompactRho
import ClassicalFPP.SectionFourExplicitLocalReversal

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private theorem local_level_map {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (f : Fin n → ℝ) :
    Finset.univ.val.map (fun t ↦ f (contentLevelIndex c a t)) =
      (contentLevelIndexSet c a).val.map f := by
  have h : Finset.univ.val.map (contentLevelIndex c a) = (contentLevelIndexSet c a).val :=
    congrArg Finset.val (Finset.map_orderEmbOfFin_univ (contentLevelIndexSet c a) rfl)
  rw [← h, Multiset.map_map]
  rfl

private theorem local_negative_level_map {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (f : Fin n → ℝ) :
    Finset.univ.val.map (fun t ↦ f (contentNegativeLevelIndex c a t)) =
      (contentLevelIndexSet c (-a)).val.map f := by
  rw [← local_level_map c (-a) f]
  change Finset.univ.val.map ((fun t ↦ f (contentLevelIndex c (-a) t)) ∘ Fin.revPerm) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "D" => originalNativeCompactWeightData n
local notation "W" => Module.Dual ℂ (originalNativeCompactCartan n)
local notation "ψ" => originalNativeCompactWeightCoordinates n
variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (contentTransformParabolic n μ hμ F hmono hodd hs))

/-- The shifted actual Levi coordinate on the positive fibre is precisely
the unitary top shifted coordinate. -/
theorem contentTransformTwistedWeight_top_shifted_coordinate
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (t : Fin (contentLevelIndexSet c a).card) :
    ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν + (2 : ℕ) • C.leviRhoCompact)
      (contentLevelIndex c a t) =
        (unitaryTopSite (contentLocalTwistedWeight c a ν) t : ℂ) := by
  rw [map_add, Pi.add_apply, contentTransformTwistedWeight_coordinates,
    originalAdaptedCartan_leviRhoCompact_level_coordinates n μ hμ c
      hs (originalContentTransform_adapted n μ hμ F hmono hodd) C a t,
    contentLevelIndex_level c a t, gradingSign_of_pos ha]
  simp only [Int.cast_one, mul_one, unitaryTopSite, contentLocalTwistedWeight]
  push_cast
  ring

/-- The shifted native coordinate on the decreasing negative fibre is
the negative of the unitary bottom shifted coordinate. -/
theorem contentTransformTwistedWeight_bottom_shifted_coordinate
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (t : Fin (contentLevelIndexSet c (-a)).card) :
    ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν + (2 : ℕ) • C.leviRhoCompact)
      (contentNegativeLevelIndex c a t) =
        -(unitaryBottomSite (contentLocalTwistedWeight c a ν) t : ℂ) := by
  rw [map_add, Pi.add_apply, contentTransformTwistedWeight_coordinates,
    originalAdaptedCartan_leviRhoCompact_negative_coordinates n μ hμ c
      hs (originalContentTransform_adapted n μ hμ F hmono hodd) C a t,
    contentNegativeLevelIndex_level c a t, gradingSign_of_neg (neg_neg_of_pos ha)]
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one,
    unitaryBottomSite, contentLocalTwistedWeight]
  push_cast
  ring

private theorem native_norm_eq_sum (ξ : W) :
    originalNativeCompactWeightForm n ξ ξ = ∑ i : Fin n, Complex.normSq (ψ ξ i) := by
  rw [originalNativeCompactWeightForm_apply]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  exact (congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := ψ ξ i))).symm

private theorem local_normSq_multiset (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ) :
    (contentLevelIndexSet c a).val.map (fun i ↦ Complex.normSq
      (ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν + (2 : ℕ) • C.leviRhoCompact) i)) +
    (contentLevelIndexSet c (-a)).val.map (fun i ↦ Complex.normSq
      (ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν + (2 : ℕ) • C.leviRhoCompact) i)) =
      (unitaryShiftedSites (contentLocalTwistedWeight c a ν)).map (fun x ↦ x ^ 2) := by
  rw [← local_level_map, ← local_negative_level_map]
  simp only [unitaryShiftedSites, Multiset.map_add, Multiset.map_map, Function.comp_def]
  congr 1
  · apply Multiset.map_congr rfl
    intro t _
    exact (congrArg Complex.normSq
      (contentTransformTwistedWeight_top_shifted_coordinate n μ hμ F hmono hodd hs C a ha ν t)).trans
        (by simp only [Complex.normSq_ofReal, pow_two, Function.comp_def])
  · apply Multiset.map_congr rfl
    intro t _
    exact (congrArg Complex.normSq
      (contentTransformTwistedWeight_bottom_shifted_coordinate n μ hμ F hmono hodd hs C a ha ν t)).trans
        (by simp only [Complex.normSq_neg, Complex.normSq_ofReal, pow_two, Function.comp_def])

/-- Equality of the local unitary shifted multisets and a fixed
complement imply equality of the actual full compact Levi quadratic norms. -/
theorem contentTransformTwistedWeight_local_norm_eq
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (hlocal : unitaryShiftedSites (contentLocalTwistedWeight c a ν) =
      unitaryShiftedSites (contentLocalTwistedWeight c a μ))
    (houtside : ∀ i, c i ≠ a → c i ≠ -a → ν i = μ i) :
    (D).weightForm
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν + (2 : ℕ) • C.leviRhoCompact)
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ν + (2 : ℕ) • C.leviRhoCompact) =
    (D).weightForm
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C μ + (2 : ℕ) • C.leviRhoCompact)
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C μ + (2 : ℕ) • C.leviRhoCompact) := by
  let f (ρ : Fin n → ℤ) (i : Fin n) : ℝ := Complex.normSq
    (ψ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C ρ + (2 : ℕ) • C.leviRhoCompact) i)
  have hd : Disjoint (contentLevelIndexSet c a) (contentLevelIndexSet c (-a)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    linarith
  let S := (contentLevelIndexSet c a).disjUnion (contentLevelIndexSet c (-a)) hd
  have hlevel : S.val.map (f ν) = S.val.map (f μ) := by
    change ((contentLevelIndexSet c a).val + (contentLevelIndexSet c (-a)).val).map _ =
      ((contentLevelIndexSet c a).val + (contentLevelIndexSet c (-a)).val).map _
    simp only [Multiset.map_add]
    exact (local_normSq_multiset n μ hμ F hmono hodd hs C a ha ν).trans
      ((congrArg (Multiset.map (fun x : ℝ ↦ x ^ 2)) hlocal).trans
        (local_normSq_multiset n μ hμ F hmono hodd hs C a ha μ).symm)
  have he : Finset.univ.val.map (f ν) = Finset.univ.val.map (f μ) := by
    apply full_axis_multiset_eq_of_level_and_complement S _ _ hlevel
    intro i hi
    have hn : c i ≠ a ∧ c i ≠ -a := by
      simpa only [S, Finset.mem_disjUnion, contentLevelIndexSet, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or] using hi
    unfold f
    simp only [map_add, Pi.add_apply, contentTransformTwistedWeight_coordinates,
      houtside i hn.1 hn.2]
  change originalNativeCompactWeightForm n _ _ = originalNativeCompactWeightForm n _ _
  rw [native_norm_eq_sum, native_norm_eq_sum]
  exact congrArg Multiset.sum he

/-- Reversal of the actual local parallelogram preserves the full
compact Levi quadratic norm, with every exterior level retained. -/
theorem contentTransformTwistedWeight_reversed_norm_eq
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight) :
    (D).weightForm
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C (contentLocalReversedRow c a d k μ) +
        (2 : ℕ) • C.leviRhoCompact)
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C (contentLocalReversedRow c a d k μ) +
        (2 : ℕ) • C.leviRhoCompact) =
    (D).weightForm
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C μ + (2 : ℕ) • C.leviRhoCompact)
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C μ + (2 : ℕ) • C.leviRhoCompact) := by
  apply contentTransformTwistedWeight_local_norm_eq n μ hμ F hmono hodd hs C a ha
    (contentLocalReversedRow c a d k μ) _ (contentLocalReversedRow_outside_level c a d k μ)
  rw [contentLocalReversedRow_twistedWeight c a d k ha μ hlocal, hlocal]
  exact unitaryParallelogram_reversed_shiftedSites d k hd hk

end ClassicalFPP.SectionFour
