import ClassicalFPP.SectionSixParameters
import ClassicalFPP.SectionSixDeformation

/-! The moving exponents, the central direction, and the type D endpoint. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSix.IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)}

def lineAt (R : IntegralDatum) (I : Finset (Fin R.f)) (t : ℝ) (i : Fin R.f) : ℝ :=
  R.x i + if i ∈ I then t else 0

theorem lineAt_moving {i : Fin R.f} (hi : i ∈ I) (t : ℝ) : R.lineAt I t i = R.x i + t :=
  by simp [lineAt, hi]

theorem lineAt_fixed {i : Fin R.f} (hi : i ∉ I) (t : ℝ) : R.lineAt I t i = R.x i :=
  by simp [lineAt, hi]

theorem lineAt_nonneg {t : ℝ} (ht : 0 ≤ t) (i : Fin R.f) : 0 ≤ R.lineAt I t i :=
  add_nonneg (R.line_nonneg i) (by split; exact ht; exact le_rfl)

theorem lineAt_zero (i : Fin R.f) : R.lineAt I 0 i = R.x i := by simp [lineAt]

theorem moving_differences {i j : Fin R.f} (hi : i ∈ I) (hj : j ∈ I) (t : ℝ) :
    R.lineAt I t i - R.lineAt I t j = R.x i - R.x j := by
  rw [lineAt_moving hi, lineAt_moving hj, add_sub_add_right_eq_sub]

/-- The velocity annihilates every root of the general linear factor
on the moving lines. It also vanishes on the fixed part. -/
theorem velocity_central (I : Finset (Fin R.f)) :
    (∀ i ∈ I, ∀ j ∈ I, (R.lineAt I 1 i - R.x i) - (R.lineAt I 1 j - R.x j) = 0) ∧
      (∀ i ∉ I, R.lineAt I 1 i - R.x i = 0) := by
  constructor
  · intro i hi j hj
    rw [lineAt_moving hi, lineAt_moving hj]
    ring
  exact fun i hi ↦ by rw [lineAt_fixed hi, sub_self]

/-- The same residual datum with precisely the moving exponents increased. -/
def atTime (R : IntegralDatum) (I : Finset (Fin R.f)) (t : ℝ) (ht : 0 ≤ t) : IntegralDatum :=
  { R with x := R.lineAt I t, line_nonneg := lineAt_nonneg ht }

namespace Admissible
variable (H : R.Admissible I)
include H

theorem atTime {t : ℝ} (ht : 0 ≤ t) : (R.atTime I t ht).Admissible I := by
  constructor
  · exact H.nonempty
  · intro hd hc
    obtain ⟨i, hi, hz⟩ := H.fixed_zero hd hc
    exact ⟨i, hi, (lineAt_fixed hi t).trans hz⟩
  · intro i hi hd
    change (R.d : ℝ) / 2 < R.lineAt I t i
    rw [lineAt_moving hi]
    exact lt_add_of_lt_of_nonneg (H.sphere i hi hd) ht
  · intro i hi j hj hij
    change 1 < R.lineAt I t i + R.lineAt I t j
    rw [lineAt_moving hi, lineAt_moving hj]
    exact moving_sum_bound ht (H.sum i hi j hj hij)
  · intro i hi j hj
    change 1 < R.lineAt I t i - R.lineAt I t j
    rw [lineAt_moving hi, lineAt_fixed hj]
    linarith [H.line i hi j hj]
  intro i hi a
  change ((R.l a : ℝ) + 1) / 2 < R.lineAt I t i - R.y a
  rw [lineAt_moving hi]
  linarith [H.plane i hi a]

theorem exchange_lines {t : ℝ} (ht : 0 ≤ t) {i j : Fin R.f} (hi : i ∈ I)
    (hj : j ∉ I) :
    1 < R.lineAt I t i - R.lineAt I t j ∧ 1 < R.lineAt I t i + R.lineAt I t j := by
  have hl : 1 < R.lineAt I t i - R.lineAt I t j := (H.atTime ht).line i hi j hj
  exact ⟨hl, by linarith [lineAt_nonneg (I := I) ht j]⟩

theorem exchange_planes {t : ℝ} (ht : 0 ≤ t) {i : Fin R.f} (hi : i ∈ I) (a : Fin R.r) :
    ((R.l a : ℝ) + 1) / 2 < R.lineAt I t i - R.y a ∧
      ((R.l a : ℝ) + 1) / 2 < R.lineAt I t i + R.y a := by
  have hl : ((R.l a : ℝ) + 1) / 2 < R.lineAt I t i - R.y a := (H.atTime ht).plane i hi a
  exact ⟨hl, by linarith [R.plane_nonneg a]⟩

/-- A zero moving exponent is possible only in the even split case with
every line moving. It is unique and lies on no root hyperplane involving
that coordinate. -/
theorem moving_zero {i : Fin R.f} (hi : i ∈ I) (hx : R.x i = 0) :
    R.d = 0 ∧ R.c % 2 = 0 ∧ R.r = 0 ∧ I = Finset.univ ∧
      (∀ j, j ≠ i → 1 < R.x j) ∧
      ∀ j, j ≠ i → R.x i - R.x j ≠ 0 ∧ R.x i + R.x j ≠ 0 := by
  have hd : R.d = 0 := by
    by_contra h
    have h' := H.sphere i hi (Nat.pos_of_ne_zero h)
    linarith [Nat.cast_nonneg (α := ℝ) R.d]
  have hall : ∀ j, j ∈ I := by
    intro j
    by_contra hj
    linarith [H.line i hi j hj, R.line_nonneg j]
  have hc : R.c % 2 = 0 := by
    by_contra h
    obtain ⟨j, hj, _⟩ := H.fixed_zero hd (by omega)
    exact hj (hall j)
  have hp (j : Fin R.f) (hji : j ≠ i) := H.sum i hi j (hall j) hji.symm
  refine ⟨hd, hc, R.no_planes_of_split hd, Finset.eq_univ_of_forall hall,
    fun j h ↦ ?_, zero_off_typeD_hyperplanes R.x i hx hp⟩
  linarith [hp j h]

theorem line_order {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i j : Fin R.f) :
    R.lineAt I s i ≤ R.lineAt I s j ↔ R.lineAt I t i ≤ R.lineAt I t j := by
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · simp only [lineAt_moving hi, lineAt_moving hj, add_le_add_iff_right]
  · constructor <;> intro h <;> linarith [(H.exchange_lines hs hi hj).1, (H.exchange_lines ht hi hj).1]
  · constructor <;> intro h <;> linarith [(H.exchange_lines hs hj hi).1, (H.exchange_lines ht hj hi).1]
  rw [lineAt_fixed hi, lineAt_fixed hi, lineAt_fixed hj, lineAt_fixed hj]

end Admissible
end ClassicalFPP.SectionSix.IntegralDatum
