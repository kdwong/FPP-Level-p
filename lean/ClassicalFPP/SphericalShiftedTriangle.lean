import ClassicalFPP.SphericalTriangular
import Mathlib.Tactic.FieldSimp

/-! Cancellation of the half-sum shift in the action on diagonal coefficients. -/

noncomputable section
open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionNine.Triangular

variable {n : ℕ} (s : ℝ) (ν : Fin (n+1) → ℝ)

/-- The normalized inducing coefficient of a single matrix entry. -/
def moved (i : Fin (n+1)) : ℝ := (ν i + s^2 * ((n : ℝ)/2 - i.val)) / s

/-- The diagonal of the triangular operator after summing over lower entries. -/
def mainDiagonal (i : Fin (n+1)) : ℝ := (ν i + s^2 * ((n : ℝ)/2)) / s

theorem mainDiagonal_antitone (hs : 0 < s) (hν : Antitone ν) :
    Antitone (mainDiagonal s ν) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (add_le_add_left (hν h) _) hs.le

theorem cancel_shift (hs : 0 < s) (c : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (moved s ν i : ℂ) * c i + (s : ℂ) * ∑ j ∈ Iio i, (c i - c j) =
      step (mainDiagonal s ν) s c i := by
  rw [sum_sub_distrib,sum_const,Fin.card_Iio,nsmul_eq_mul]
  simp only [step,moved,mainDiagonal,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp
  <;> ring

end ClassicalFPP.SectionNine.Triangular
