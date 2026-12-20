import ClassicalFPP.SplitSymplecticEndRankOneIndex
import ClassicalFPP.SplitSymplecticEndRealParabolicGroup

/-!
# The rank-one symplectic line parabolic in special linear coordinates

The rank-one real symplectic line parabolic stabilizes the first coordinate
line. Under the explicit symplectic--special-linear homeomorphism, this is
exactly the condition that the lower-left matrix entry vanish.
-/

noncomputable section
open Matrix ClassicalFPP.SplitSymplecticEnd
open Langlands.RealCoveringGroups

/-- In rank one, stabilization of the active line is equivalent to vanishing
of the lower-left matrix entry. -/
theorem rank_one_real_line_parabolic_iff_lower_left_zero
    (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    g ∈ realLineParabolic 1 0 ↔
      g.val (Sum.inr 0) (Sum.inl 0) = 0 := by
  rw [mem_realLineParabolic_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h := congrFun ha (Sum.inr 0)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
  · intro h
    refine ⟨g.val (Sum.inl 0) (Sum.inl 0), ?_⟩
    funext j
    rcases j with (j | j) <;> fin_cases j
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h

/-- The rank-one group homeomorphism retains the lower-left matrix entry. -/
theorem real_symplectic_fin_one_SL2_lower_left
    (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    (real_symplectic_fin_one_SL2_homeomorph g).val 1 0 =
      g.val (Sum.inr 0) (Sum.inl 0) := by
  rfl

/-- The original rank-one symplectic line parabolic is the inverse image
of the upper triangular matrices in `SL₂(ℝ)`. -/
theorem rank_one_real_line_parabolic_iff_SL2_upper_triangular
    (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    g ∈ realLineParabolic 1 0 ↔
      (real_symplectic_fin_one_SL2_homeomorph g).val 1 0 = 0 := by
  rw [rank_one_real_line_parabolic_iff_lower_left_zero,
    real_symplectic_fin_one_SL2_lower_left]
