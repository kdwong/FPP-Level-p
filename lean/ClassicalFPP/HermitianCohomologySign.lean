import SharedGK.Modules.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ClassicalFPP

open scoped ComplexConjugate

/-- The real unit required by the integer Hom differential convention. -/
def hermitianCohomologySign : ℕ → ℤˣ
  | 0 => 1
  | n + 1 => hermitianCohomologySign n * ((n + 1 : ℕ) : ℤ).negOnePow

/-- The successive degree factor cancels the next Hom differential sign. -/
theorem hermitianCohomologySign_succ_mul (n : ℕ) :
    hermitianCohomologySign (n + 1) * ((n + 1 : ℕ) : ℤ).negOnePow =
      hermitianCohomologySign n := by
  rw [hermitianCohomologySign, mul_assoc, Int.units_mul_self, mul_one]

/-- The degree sign is an involution. -/
theorem hermitianCohomologySign_mul_self (n : ℕ) :
    hermitianCohomologySign n * hermitianCohomologySign n = 1 := by
  induction n with
  | zero => simp [hermitianCohomologySign]
  | succ n ih =>
      rw [hermitianCohomologySign]
      calc
        _ = (hermitianCohomologySign n * hermitianCohomologySign n) *
            (((n + 1 : ℕ) : ℤ).negOnePow * ((n + 1 : ℕ) : ℤ).negOnePow) := by
          ac_rfl
        _ = 1 := by rw [ih, Int.units_mul_self, one_mul]

/-- On a positive diagonal, the two cohomological signs cancel in the
normalized Hermitian pairing. -/
theorem hermitianCohomologySign_positive_factor (n d : ℕ) (hd : 0 < d)
    (z w : ℂ) (hz : 0 < z.re)
    (hw : 0 < w.re) (hwi : w.im = 0) :
    0 < (hermitianCohomologySign n •
      (hermitianCohomologySign n • ((conj z / (d : ℂ)) * w))).re := by
  rw [smul_smul, hermitianCohomologySign_mul_self, one_smul]
  simp only [Complex.mul_re, Complex.div_natCast_re, Complex.conj_re,
    hwi, mul_zero, sub_zero]
  exact mul_pos (div_pos hz (Nat.cast_pos.mpr hd)) hw

end ClassicalFPP

