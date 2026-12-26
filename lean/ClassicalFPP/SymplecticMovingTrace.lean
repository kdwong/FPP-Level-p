import ClassicalFPP.SymplecticDiagonalEntries
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination

/-! The defining trace identities for a split symplectic moving direction. -/

noncomputable section
open Matrix LieAlgebra
set_option autoImplicit false

namespace ClassicalFPP

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A weighted sum of positive symplectic diagonal entries is half the
defining trace pairing with the corresponding signed diagonal. -/
theorem symplectic_positive_diagonal_sum_eq_half_trace
    (r : A → ℂ) (X : LieAlgebra.Symplectic.sp A ℂ) :
    (∑ i, r i * X.val (.inl i) (.inl i)) =
      (1 / 2 : ℂ) * Matrix.trace
        (Matrix.diagonal (Sum.elim r (fun i ↦ -r i)) * X.val) := by
  have hn (i : A) : X.val (.inr i) (.inr i) = -X.val (.inl i) (.inl i) := by
    have h := symplectic_diagonal_pair X i
    linear_combination h
  have ht : Matrix.trace (Matrix.diagonal (Sum.elim r (fun i ↦ -r i)) * X.val) =
      ∑ i, (2 : ℂ) * (r i * X.val (.inl i) (.inl i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn]
    ring
  rw [ht, ← Finset.mul_sum]
  ring

/-- The defining trace pairing of a negative and a positive eigenspace
of an inner involution is zero. -/
theorem matrix_trace_mul_eq_zero_of_involution
    (H S X : Matrix A A ℂ) (hH : H * H = 1)
    (hS : H * S * H = -S) (hX : H * X * H = X) :
    Matrix.trace (S * X) = 0 := by
  have he : Matrix.trace ((H * S * H) * (H * X * H)) = Matrix.trace (S * X) := by
    calc
      _ = Matrix.trace (H * (S * X) * H) := by
        congr 1
        calc
          _ = H * S * (H * H) * X * H := by noncomm_ring
          _ = _ := by rw [hH, Matrix.mul_one]; noncomm_ring
      _ = Matrix.trace (S * X) := by
        rw [Matrix.trace_mul_cycle, hH, Matrix.one_mul]
  rw [hS, hX, Matrix.neg_mul, Matrix.trace_neg] at he
  have hz : (2 : ℂ) * Matrix.trace (S * X) = 0 := by linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end ClassicalFPP
