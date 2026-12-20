import ClassicalFPP.SectionFourTrivialCoarsenedLevi

/-! Integral cocharacters with the same signed flag as the real split diagonal. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

/-- A real split diagonal has an integral cocharacter with the same
strict and equal comparisons on its signed defining weights. -/
theorem exists_integral_symplectic_split_grading {n : ℕ} (c : Fin n → ℝ) :
    ∃ m : Fin n → ℤ, ∀ i j : Fin n ⊕ Fin n,
      Sum.elim m (fun r ↦ -m r) i <
        Sum.elim m (fun r ↦ -m r) j ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j := by
  classical
  let A := Finset.univ.image (fun i : Fin n ↦ |c i|)
  let S (x : ℝ) := A.filter (fun y ↦ 0 < y ∧ y ≤ x)
  let count (x : ℝ) : ℤ := (S x).card
  have hz : count 0 = 0 := by simp [count, S]
  have hc_mono : Monotone count := by
    intro x y hxy
    apply Int.ofNat_le.mpr
    apply Finset.card_le_card
    intro v hv
    simp only [S, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1, hv.2.2.trans hxy⟩
  have hc_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ∈ A) : count x < count y := by
    apply Int.ofNat_lt.mpr
    apply Finset.card_lt_card
    have hsub : S x ⊆ S y := by
      intro v hv
      simp only [S, Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hv.2.1, hv.2.2.trans hxy.le⟩
    have hym : y ∈ S y := Finset.mem_filter.mpr ⟨hy, hx.trans_lt hxy, le_rfl⟩
    have hyn : y ∉ S x := fun h ↦ (not_le_of_gt hxy) (Finset.mem_filter.mp h).2.2
    exact (Finset.ssubset_iff_subset_ne).mpr ⟨hsub, fun he ↦ hyn (he ▸ hym)⟩
  let F (x : ℝ) : ℤ := if 0 ≤ x then count x else -count (-x)
  have hneg (x : ℝ) : F (-x) = -F x := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [F, h.not_ge, (neg_pos.mpr h).le]
    · simp [F, hz]
    · simp [F, h.le, (neg_neg_of_pos h).not_ge]
  have hF {x y : ℝ} (hx : |x| ∈ A) (hy : |y| ∈ A) (hxy : x < y) : F x < F y := by
    by_cases hxpos : 0 ≤ x
    · have hp := hxpos.trans_lt hxy
      simpa [F, hxpos, hp.le] using hc_lt hxpos hxy ((abs_of_pos hp) ▸ hy)
    · have hxneg := lt_of_not_ge hxpos
      by_cases hypos : 0 ≤ y
      · have ha := hc_lt (show (0 : ℝ) ≤ 0 from le_rfl) (neg_pos.mpr hxneg)
          ((abs_of_neg hxneg) ▸ hx)
        have hb := hc_mono hypos
        have hlt : -count (-x) < count y := by rw [hz] at ha hb; omega
        simpa [F, hxpos, hypos] using hlt
      · have hyneg := lt_of_not_ge hypos
        have hlt := hc_lt (neg_nonneg.mpr hyneg.le) (neg_lt_neg hxy)
          ((abs_of_neg hxneg) ▸ hx)
        simpa [F, hxpos, hypos] using neg_lt_neg hlt
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
  let m := fun i ↦ F (c i)
  have hmw (i : Fin n ⊕ Fin n) : Sum.elim m (fun r ↦ -m r) i = F (w i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (hneg (c i)).symm
  have hm (i : Fin n ⊕ Fin n) : |w i| ∈ A := by
    cases i with
    | inl i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    | inr i =>
      change |-c i| ∈ A
      rw [abs_neg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨m, fun i j ↦ ?_⟩
  rw [hmw, hmw]
  refine ⟨fun h ↦ ?_, hF (hm i) (hm j)⟩
  rcases lt_trichotomy (w i) (w j) with hij | hij | hij
  · exact hij
  · exact (lt_irrefl _ (hij ▸ h)).elim
  · exact ((hF (hm j) (hm i) hij).not_gt h).elim

end ClassicalFPP.SectionFour
