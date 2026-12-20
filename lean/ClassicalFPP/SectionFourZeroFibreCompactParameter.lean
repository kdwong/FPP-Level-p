import ClassicalFPP.SectionFourCentralContents
import ClassicalFPP.SectionFourZeroFactorAxes
import ClassicalFPP.SectionFourOriginalLowestRho

/-! The compact parameter on the actual zero-content symplectic factor. -/

noncomputable section
open scoped Classical BigOperators
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

theorem contentLevel_zero_card_partition (c : Fin n → ℝ) :
    contentAboveCount c 0 + (contentLevelIndexSet c 0).card + contentBelowCount c 0 = n := by
  have hs : (∑ i : Fin n, ((if 0 < c i then 1 else 0) +
      (if c i = 0 then 1 else 0) + (if c i < 0 then 1 else 0) : ℕ)) = n := by
    calc
      _ = ∑ _ : Fin n, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases lt_trichotomy (c i) 0 with h | h | h
        · simp [h, h.ne, h.not_gt]
        · simp [h]
        · simp [h, h.ne.symm, h.not_gt]
      _ = n := by simp
  simpa only [contentAboveCount, contentBelowCount, contentLevelIndexSet,
    Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_add_distrib] using hs

/-- The actual zero-fibre compact row, with the exterior central
translation subtracted and the original increasing order retained. -/
def zeroContentFibreWeight (μ : Fin n → ℤ)
    (i : Fin (contentLevelIndexSet (signedContent μ) 0).card) : ℤ :=
  μ (contentLevelIndex (signedContent μ) 0 i) -
    ((contentAboveCount (signedContent μ) 0 : ℤ) - contentBelowCount (signedContent μ) 0)

theorem zeroContentFibreWeight_antitone (μ : Fin n → ℤ) (hμ : Antitone μ) :
    Antitone (zeroContentFibreWeight μ) := by
  intro i j hij
  exact sub_le_sub_right (hμ ((contentLevelIndex (signedContent μ) 0).monotone hij)) _

/-- The shifted sites of the zero factor are exactly the original
shifted sites at its actual ordered axes. -/
theorem zeroContentFibreWeight_site (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin (contentLevelIndexSet (signedContent μ) 0).card) :
    site (zeroContentFibreWeight μ) i = site μ (contentLevelIndex (signedContent μ) 0 i) := by
  have hp := antitone_real_level_position (signedContent μ) (signedContent_antitone μ hμ) 0 i
  have hc := contentLevel_zero_card_partition (signedContent μ)
  dsimp only [site, zeroContentFibreWeight]
  rw [hp]
  omega

theorem zeroContentFibreWeight_absoluteSites (μ : Fin n → ℤ) (hμ : Antitone μ) :
    absoluteSites (zeroContentFibreWeight μ) =
      (contentLevelIndexSet (signedContent μ) 0).val.map (fun i ↦ (site μ i).natAbs) := by
  have he : Finset.univ.val.map (contentLevelIndex (signedContent μ) 0) =
      (contentLevelIndexSet (signedContent μ) 0).val := by
    simpa only [contentLevelIndex, Finset.map_val, RelEmbedding.coe_toEmbedding] using congrArg Finset.val
      (Finset.map_orderEmbOfFin_univ (contentLevelIndexSet (signedContent μ) 0) rfl)
  simp only [absoluteSites, zeroContentFibreWeight_site μ hμ]
  change Finset.univ.val.map
    ((fun i ↦ (site μ i).natAbs) ∘ contentLevelIndex (signedContent μ) 0) = _
  rw [← Multiset.map_map, he]

theorem zero_content_site_lt_nonzero (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hi : signedContent μ i = 0) (hj : signedContent μ j ≠ 0) :
    (site μ i).natAbs < (site μ j).natAbs := by
  by_contra hn
  have hm := absoluteContent_monotone μ hμ j i (le_of_not_gt hn)
  rw [← abs_signedContent, ← abs_signedContent, hi, abs_zero] at hm
  exact (abs_pos.mpr hj).not_ge hm

/-- Deleting the strictly larger nonzero-content sites leaves the
compact parameter of the zero fibre equal to zero. -/
theorem zeroContentFibreWeight_signedContent (μ : Fin n → ℤ) (hμ : Antitone μ) :
    signedContent (zeroContentFibreWeight μ) = 0 := by
  let inside := (contentLevelIndexSet (signedContent μ) 0).val.map (fun i ↦ (site μ i).natAbs)
  let outside := (Finset.univ.filter (fun i ↦ signedContent μ i ≠ 0)).val.map
    (fun i ↦ (site μ i).natAbs)
  have hfull : inside + outside = absoluteSites μ := by
    change ((Finset.univ.val.filter (fun i ↦ signedContent μ i = 0)).map
      (fun i ↦ (site μ i).natAbs)) +
      ((Finset.univ.val.filter (fun i ↦ ¬ signedContent μ i = 0)).map
        (fun i ↦ (site μ i).natAbs)) = _
    rw [← Multiset.map_add, Multiset.filter_add_not]
    rfl
  funext i
  let j := contentLevelIndex (signedContent μ) 0 i
  have hj : signedContent μ j = 0 := contentLevelIndex_level (signedContent μ) 0 i
  have hsep (x : ℕ) (hx : x ∈ outside) : (site μ j).natAbs < x := by
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    exact zero_content_site_lt_nonzero μ hμ j k hj
      (Finset.mem_filter.mp (Finset.mem_val.mp hk)).2
  change signedContent (zeroContentFibreWeight μ) i = 0
  rw [signedContent, zeroContentFibreWeight_site μ hμ,
    zeroContentFibreWeight_absoluteSites μ hμ]
  change (Int.sign (site μ j) : ℝ) * splitSymplecticContent inside (site μ j).natAbs = 0
  rw [← splitSymplecticContent_add_above inside outside _ hsep, hfull]
  exact hj

theorem zeroContentFibreWeight_compactParameter (μ : Fin n → ℤ) (hμ : Antitone μ) :
    IsCompactParameter (zeroContentFibreWeight μ) 0 :=
  (compactParameter_iff_signedContent _ (zeroContentFibreWeight_antitone μ hμ) 0).mpr
    (zeroContentFibreWeight_signedContent μ hμ).symm

private theorem integer_perturbation_positive_iff (m : ℤ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1) : 0 < (m : ℝ) + t ↔ 0 ≤ m := by
  constructor
  · intro h
    by_contra hn
    have hm : m ≤ -1 := by omega
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    linarith
  · intro h
    have hm : (0 : ℝ) ≤ m := by exact_mod_cast h
    linarith

private theorem positiveVector_sum_iff {m : ℕ} (ν : Fin m → ℤ) (i j : Fin m) :
    0 < originalLowestPositiveVector ν i + originalLowestPositiveVector ν j ↔
      0 ≤ site ν i + site ν j := by
  have hi := originalLowestPerturbation_bounds m i
  have hj := originalLowestPerturbation_bounds m j
  have he : originalLowestPositiveVector ν i + originalLowestPositiveVector ν j =
      ((site ν i + site ν j : ℤ) : ℝ) +
        (originalLowestPerturbation m i + originalLowestPerturbation m j) := by
    simp only [originalLowestPositiveVector, Int.cast_add]
    ring
  rw [he]
  exact integer_perturbation_positive_iff _ _ (by linarith) (by linarith)

/-- The inherited and local positive elements have the same signs on
the roots supported on one zero-fibre axis. -/
theorem zeroContentFibreWeight_positive_iff (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin (contentLevelIndexSet (signedContent μ) 0).card) :
    0 < originalLowestPositiveVector (zeroContentFibreWeight μ) i ↔
      0 < originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 i) := by
  rw [originalLowestPositiveVector_positive_iff, originalLowestPositiveVector_positive_iff,
    zeroContentFibreWeight_site μ hμ]

/-- The inherited and local positive elements have the same signs on
the sum roots of the zero fibre. -/
theorem zeroContentFibreWeight_positive_sum_iff (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin (contentLevelIndexSet (signedContent μ) 0).card) :
    0 < originalLowestPositiveVector (zeroContentFibreWeight μ) i +
      originalLowestPositiveVector (zeroContentFibreWeight μ) j ↔
    0 < originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 i) +
      originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 j) := by
  rw [positiveVector_sum_iff, positiveVector_sum_iff,
    zeroContentFibreWeight_site μ hμ, zeroContentFibreWeight_site μ hμ]

/-- The inherited and local positive elements give the same order on
the zero-fibre axes, hence the same signs on their difference roots. -/
theorem zeroContentFibreWeight_positive_order_iff (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin (contentLevelIndexSet (signedContent μ) 0).card) :
    originalLowestPositiveVector (zeroContentFibreWeight μ) i <
      originalLowestPositiveVector (zeroContentFibreWeight μ) j ↔
    originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 i) <
      originalLowestPositiveVector μ (contentLevelIndex (signedContent μ) 0 j) := by
  rw [(originalLowestPositiveVector_strictAnti _ (zeroContentFibreWeight_antitone μ hμ)).lt_iff_gt,
    (originalLowestPositiveVector_strictAnti μ hμ).lt_iff_gt,
    (contentLevelIndex (signedContent μ) 0).lt_iff_lt]

end ClassicalFPP.SectionFour
