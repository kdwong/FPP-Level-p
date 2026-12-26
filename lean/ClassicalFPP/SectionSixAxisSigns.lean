import ClassicalFPP.SectionSixHarmonicColumns
import ClassicalFPP.SectionSixMovingRay
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Orientation of the real split parameters. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSix

variable {A : Type*} [Fintype A] [DecidableEq A]

private def axisSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

private theorem axisSign_mul (x : ℝ) : axisSign x * x = |x| := by
  unfold axisSign
  split
  · rw [neg_one_mul, abs_of_neg (by assumption)]
  · rw [one_mul, abs_of_nonneg (by linarith)]

private theorem axisSign_square (x : ℝ) : axisSign x * axisSign x = 1 := by
  unfold axisSign
  split <;> norm_num

/-- An axis of zero parameter can absorb the orientation of all the
changes of sign. All coordinates except that one retain their prescribed
sign changes. -/
private theorem compensate (x : A → ℝ) (a : A) (ha : x a = 0) :
    ∃ s : A → ℝ, (∏ i, s i) = 1 ∧ (∀ i, s i * s i = 1) ∧
      (∀ i, s i * x i = |x i|) ∧ ∀ i, i ≠ a → s i = axisSign (x i) := by
  let d := ∏ i, axisSign (x i)
  have hd : d * d = 1 := by
    unfold d
    rw [← Finset.prod_mul_distrib]
    simp only [axisSign_square, Finset.prod_const_one]
  let s := fun i ↦ axisSign (x i) * if i = a then d else 1
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · unfold s
    rw [Finset.prod_mul_distrib]
    simpa only [Finset.prod_ite_eq', Finset.mem_univ, if_true] using hd
  · intro i
    unfold s
    by_cases h : i = a
    · rw [if_pos h, mul_mul_mul_comm, axisSign_square, hd, one_mul]
    simp only [if_neg h, mul_one, axisSign_square]
  · intro i
    by_cases h : i = a
    · rw [h, ha, mul_zero, abs_zero]
    simp only [s, if_neg h, mul_one, axisSign_mul]
  · intro i h
    simp only [s, if_neg h, mul_one]

namespace IntegralDatum

variable (R : IntegralDatum)

/-- The axes of the larger compact group, indexed in the same way
as the smaller axes followed by the unmatched ones. -/
abbrev LargeAxis := R.Axis ⊕ Fin R.d

def splitAxes (x : Fin R.f → ℝ) (y : Fin R.r → ℝ) : R.LargeAxis → ℝ :=
  Sum.elim (Sum.elim (Sum.elim y y) x) (fun _ ↦ 0)

theorem axis_card : Fintype.card R.LargeAxis = R.c + R.d := by
  simp only [LargeAxis, Axis, Fintype.card_sum, Fintype.card_fin, c, two_mul]

/-- The rectangular matrix of the split Cartan in the orthogonal frame. -/
def splitMatrix (x : Fin R.f → ℝ) (y : Fin R.r → ℝ) : Matrix R.LargeAxis R.Axis ℝ :=
  Matrix.of fun i j ↦ if i = .inl j then R.splitAxes x y i else 0

variable {R} {I : Finset (Fin R.f)}

theorem Admissible.free_axis (h : R.Admissible I) (ho : R.d ≠ 0 ∨ R.c % 2 = 1) :
    ∃ a : R.LargeAxis, (∀ i, a ≠ .inl (R.plusAxis i) ∧ a ≠ .inl (R.minusAxis i)) ∧
      ∀ t : ℝ, R.splitAxes (R.lineAt I t) R.y a = 0 := by
  by_cases hd : R.d = 0
  · obtain ⟨i, hi, hz⟩ := h.fixed_zero hd (ho.resolve_left (not_not.mpr hd))
    refine ⟨.inl (R.realAxis i), fun _ ↦ by simp [realAxis, plusAxis, minusAxis], ?_⟩
    intro t
    exact (lineAt_fixed hi t).trans hz
  exact ⟨.inr ⟨0, Nat.pos_of_ne_zero hd⟩, fun _ ↦ by simp, fun _ ↦ rfl⟩

/-- Both axes of every plane are reversed together. The large-row
orthogonal matrix belongs to the special orthogonal group except
possibly in even split rank, where the large row admits the outer
reflection. The odd split case uses the fixed zero line. -/
theorem normalize_signs (R : IntegralDatum) (hz : R.SplitZero)
    (x : Fin R.f → ℝ) (y : Fin R.r → ℝ)
    (hx : ∀ i, |x i| = R.x i) (hy : ∀ i, |y i| = R.y i) :
    ∃ s : R.LargeAxis → ℝ,
      (diagonal s)ᵀ * diagonal s = 1 ∧
      (∀ i, s (.inl (R.plusAxis i)) = s (.inl (R.minusAxis i))) ∧
      (R.d ≠ 0 ∨ R.c % 2 = 1 → (diagonal s).det = 1) ∧
      diagonal s * R.splitMatrix x y = R.splitMatrix R.x R.y := by
  let v := R.splitAxes x y
  have signs : ∃ s : R.LargeAxis → ℝ, (∀ i, s i * s i = 1) ∧
      (∀ i, s i * v i = |v i|) ∧
      (∀ i, s (.inl (R.plusAxis i)) = s (.inl (R.minusAxis i))) ∧
      (R.d ≠ 0 ∨ R.c % 2 = 1 → (∏ i, s i) = 1) := by
    by_cases he : R.d ≠ 0 ∨ R.c % 2 = 1
    · obtain ⟨a, ha, hv⟩ : ∃ a : R.LargeAxis,
          (∀ i, a ≠ .inl (R.plusAxis i) ∧ a ≠ .inl (R.minusAxis i)) ∧ v a = 0 := by
        by_cases hd : R.d = 0
        · obtain ⟨i, hi⟩ := hz hd (he.resolve_left (not_not.mpr hd))
          exact ⟨.inl (R.realAxis i), fun _ ↦ by simp [realAxis, plusAxis, minusAxis],
            abs_eq_zero.mp ((hx i).trans hi)⟩
        exact ⟨.inr ⟨0, Nat.pos_of_ne_zero hd⟩, fun _ ↦ by simp, rfl⟩
      obtain ⟨s, hd, hs, h, heq⟩ := compensate v a hv
      refine ⟨s, hs, h, fun i ↦ ?_, fun _ ↦ hd⟩
      rw [heq _ (ha i).1.symm, heq _ (ha i).2.symm]
      rfl
    exact ⟨fun i ↦ axisSign (v i), fun _ ↦ axisSign_square _, fun _ ↦ axisSign_mul _,
      fun _ ↦ rfl, fun h ↦ (he h).elim⟩
  obtain ⟨s, hs, hv, hp, hd⟩ := signs
  refine ⟨s, ?_, hp, fun h ↦ (Matrix.det_diagonal (d := s)).trans (hd h), ?_⟩
  · rw [diagonal_transpose, diagonal_mul_diagonal, show (fun i ↦ s i * s i) = fun _ ↦ 1 from
      funext hs, diagonal_one]
  · ext i j
    rw [diagonal_mul, splitMatrix, splitMatrix, of_apply, of_apply]
    by_cases he : i = .inl j
    · rw [if_pos he, if_pos he, hv]
      rw [he]
      rcases j with (a | a) | a
      · exact hy a
      · exact hy a
      · exact hx a
    rw [if_neg he, if_neg he, mul_zero]

end IntegralDatum
end ClassicalFPP.SectionSix
