import ClassicalFPP.SectionFiveDeformation

/-! The prescribed moving exponents of Proposition 5.3 and their strict wall inequalities. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP.SectionFive

/-- The numerical hypotheses of Proposition 5.3. The compact row is fixed;
the nonempty set of moving lines contains only degrees zero and one. -/
structure QuaternionicDeformationParameters (s m : ℕ) (lam : Fin s → ℕ) where
  exponents : Fin s → ℝ
  moving : Finset (Fin s)
  moving_nonempty : moving.Nonempty
  cutoff : ℝ
  exponents_nonnegative : ∀ i, 0 ≤ exponents i
  residual_bound : (m : ℝ) ≤ cutoff
  moving_degree : ∀ i ∈ moving, lam i ≤ 1
  fixed_bound : ∀ i ∉ moving, exponents i + ((lam i : ℝ) + 1) / 2 ≤ cutoff
  moving_zero : ∀ i ∈ moving, lam i = 0 → cutoff + 3 / 2 < exponents i
  moving_one : ∀ i ∈ moving, lam i = 1 → max cutoff (1 / 2) < exponents i

namespace QuaternionicDeformationParameters

variable {s m : ℕ} {lam : Fin s → ℕ} (D : QuaternionicDeformationParameters s m lam)

/-- Every moving exponent is increased by the same real parameter. -/
def exponentsAt (v : ℝ) (i : Fin s) : ℝ :=
  D.exponents i + if i ∈ D.moving then v else 0

theorem exponentsAt_moving (v : ℝ) {i : Fin s} (hi : i ∈ D.moving) :
    D.exponentsAt v i = D.exponents i + v := by
  simp only [exponentsAt, if_pos hi]

theorem exponentsAt_fixed (v : ℝ) {i : Fin s} (hi : i ∉ D.moving) :
    D.exponentsAt v i = D.exponents i := by
  simp only [exponentsAt, if_neg hi, add_zero]

theorem cutoff_nonnegative : 0 ≤ D.cutoff :=
  (Nat.cast_nonneg m).trans D.residual_bound

theorem exponentsAt_nonnegative {v : ℝ} (hv : 0 ≤ v) (i : Fin s) :
    0 ≤ D.exponentsAt v i := by
  classical
  by_cases hi : i ∈ D.moving
  · rw [D.exponentsAt_moving v hi]
    exact add_nonneg (D.exponents_nonnegative i) hv
  · rw [D.exponentsAt_fixed v hi]
    exact D.exponents_nonnegative i

theorem fixed_abs_bound {j : Fin s} (hj : j ∉ D.moving) :
    |D.exponents j| + ((lam j : ℝ) + 1) / 2 ≤ D.cutoff := by
  simpa only [abs_of_nonneg (D.exponents_nonnegative j)] using D.fixed_bound j hj

theorem moving_gt_cutoff {i : Fin s} (hi : i ∈ D.moving) :
    D.cutoff < D.exponents i := by
  have hk := D.moving_degree i hi
  rcases (show lam i = 0 ∨ lam i = 1 by omega) with hk | hk
  · linarith [D.moving_zero i hi hk]
  · exact (le_max_left _ _).trans_lt (D.moving_one i hi hk)

/-- Moving lines remain strictly above fixed lines throughout the ray. -/
theorem moving_above_fixed {v : ℝ} (hv : 0 ≤ v)
    {i j : Fin s} (hi : i ∈ D.moving) (hj : j ∉ D.moving) :
    D.exponentsAt v j < D.exponentsAt v i := by
  rw [D.exponentsAt_fixed v hj, D.exponentsAt_moving v hi]
  have hk : (0 : ℝ) ≤ lam j := Nat.cast_nonneg _
  linarith [D.fixed_bound j hj, D.moving_gt_cutoff hi]

/-- Differences internal to the moving block are independent of the parameter. -/
theorem moving_difference_constant (v : ℝ) {i j : Fin s}
    (hi : i ∈ D.moving) (hj : j ∈ D.moving) :
    D.exponentsAt v i - D.exponentsAt v j = D.exponents i - D.exponents j := by
  rw [D.exponentsAt_moving v hi, D.exponentsAt_moving v hj]
  ring

/-- The end and both moving--fixed exchange walls for a degree-zero line
are strictly below the prescribed parameters for every nonnegative displacement. -/
theorem zero_line_walls {v : ℝ} (hv : 0 ≤ v) {i j : Fin s}
    (hi : i ∈ D.moving) (hk : lam i = 0) (hj : j ∉ D.moving) :
    (m : ℝ) + 3 / 2 < D.exponentsAt v i ∧
      ((lam j : ℝ) + 4) / 2 < D.exponentsAt v i - D.exponentsAt v j ∧
      ((lam j : ℝ) + 4) / 2 < D.exponentsAt v i + D.exponentsAt v j := by
  simpa only [D.exponentsAt_moving v hi, D.exponentsAt_fixed v hj] using
    moving_weight_zero_bounds (D.moving_zero i hi hk) D.residual_bound (D.fixed_abs_bound hj) hv

/-- The corresponding degree-one walls, including the strict half-unit bound. -/
theorem one_line_walls {v : ℝ} (hv : 0 ≤ v) {i j : Fin s}
    (hi : i ∈ D.moving) (hk : lam i = 1) (hj : j ∉ D.moving) :
    (m : ℝ) < D.exponentsAt v i ∧
      ((lam j : ℝ) + 1) / 2 < D.exponentsAt v i - D.exponentsAt v j ∧
      ((lam j : ℝ) + 1) / 2 < D.exponentsAt v i + D.exponentsAt v j ∧
      1 / 2 < D.exponentsAt v i := by
  simpa only [D.exponentsAt_moving v hi, D.exponentsAt_fixed v hj] using
    moving_weight_one_bounds (D.moving_one i hi hk) D.residual_bound (D.fixed_abs_bound hj) hv

theorem zero_line_end_wall {v : ℝ} (hv : 0 ≤ v) {i : Fin s}
    (hi : i ∈ D.moving) (hk : lam i = 0) : (m : ℝ) + 3 / 2 < D.exponentsAt v i := by
  rw [D.exponentsAt_moving v hi]
  linarith [D.moving_zero i hi hk, D.residual_bound]

theorem one_line_end_wall {v : ℝ} (hv : 0 ≤ v) {i : Fin s}
    (hi : i ∈ D.moving) (hk : lam i = 1) : (m : ℝ) < D.exponentsAt v i := by
  rw [D.exponentsAt_moving v hi]
  have he := D.moving_one i hi hk
  linarith [le_max_left D.cutoff (1 / 2), D.residual_bound]

theorem zero_moving_sum {v : ℝ} (hv : 0 ≤ v) {i j : Fin s}
    (hi : i ∈ D.moving) (hj : j ∈ D.moving) (hki : lam i = 0) (hkj : lam j = 0) :
    2 < D.exponentsAt v i + D.exponentsAt v j := by
  rw [D.exponentsAt_moving v hi, D.exponentsAt_moving v hj]
  exact (moving_sums D.cutoff_nonnegative hv).1 (D.moving_zero i hi hki) (D.moving_zero j hj hkj)

theorem one_moving_sum {v : ℝ} (hv : 0 ≤ v) {i j : Fin s}
    (hi : i ∈ D.moving) (hj : j ∈ D.moving) (hki : lam i = 1) (hkj : lam j = 1) :
    1 < D.exponentsAt v i + D.exponentsAt v j := by
  rw [D.exponentsAt_moving v hi, D.exponentsAt_moving v hj]
  exact (moving_sums D.cutoff_nonnegative hv).2 (D.moving_one i hi hki) (D.moving_one j hj hkj)

end QuaternionicDeformationParameters
end ClassicalFPP.SectionFive
