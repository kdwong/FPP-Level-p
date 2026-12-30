import SharedGK.Modules.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

namespace ClassicalFPP.SectionThree

/-- The holomorphic extension of the circle character of degree j. -/
def circleWeight (j : ℤ) (z : ℂ) : ℂ := Complex.exp ((j : ℂ) * z * Complex.I)

/-- The normalized circle differential operator for the raising vector.
The circle parameter is the restriction of z to the real axis. -/
def circleRaisingOperator (u : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (2 * z * Complex.I) * ((u + 1) * f z - Complex.I * deriv f z) / 2

theorem circleWeight_deriv (j : ℤ) (z : ℂ) :
    deriv (circleWeight j) z = circleWeight j z * ((j : ℂ) * Complex.I) := by
  change deriv (fun x : ℂ ↦ Complex.exp ((j : ℂ) * x * Complex.I)) z =
    Complex.exp ((j : ℂ) * z * Complex.I) * ((j : ℂ) * Complex.I)
  simpa only [id_eq, mul_one] using
    ((((hasDerivAt_id z).const_mul (j : ℂ)).mul_const Complex.I).cexp).deriv

/-- The Fourier identity in Remark 3.8, in the normalized vector-field realization. -/
theorem circle_raising_weight (u : ℂ) (j : ℤ) (z : ℂ) :
    circleRaisingOperator u (circleWeight j) z =
      ((u + (j : ℂ) + 1) / 2) * circleWeight (j + 2) z := by
  have hI : Complex.I * (circleWeight j z * ((j : ℂ) * Complex.I)) =
      -(j : ℂ) * circleWeight j z := by
    calc
      _ = (j : ℂ) * circleWeight j z * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have he : circleWeight (j + 2) z = Complex.exp (2 * z * Complex.I) * circleWeight j z := by
    simp only [circleWeight, Int.cast_add, Int.cast_ofNat]
    rw [show ((j : ℂ) + 2) * z * Complex.I =
      2 * z * Complex.I + (j : ℂ) * z * Complex.I by ring, Complex.exp_add]
  unfold circleRaisingOperator
  rw [circleWeight_deriv, hI, he]
  ring

/-- The equal-parity and end-transition thresholds in Remark 3.8. -/
theorem circle_transition_coefficients (u : ℂ) :
    (u + (0 : ℤ) + 1) / 2 = (u + 1) / 2 ∧
      (u + (-1 : ℤ) + 1) / 2 = u / 2 := by
  norm_num

/-- Restriction of a circle character to the common element −1 of the two
real-line compact factors. The right hand side is the product of their parity characters. -/
def RealLinePairDegree (ε₁ ε₂ j : ℤ) : Prop :=
  (-1 : ℂ) ^ j = (-1 : ℂ) ^ ε₁ * (-1 : ℂ) ^ ε₂

/-- Equal parities admit degrees zero and two; opposite parities admit degree one. -/
theorem real_line_pair_degrees (ε₁ ε₂ : ℤ)
    (h₁ : ε₁ = 0 ∨ ε₁ = 1) (h₂ : ε₂ = 0 ∨ ε₂ = 1) :
    (RealLinePairDegree ε₁ ε₂ 0 ↔ ε₁ = ε₂) ∧
      (RealLinePairDegree ε₁ ε₂ 2 ↔ ε₁ = ε₂) ∧
      (RealLinePairDegree ε₁ ε₂ 1 ↔ ε₁ ≠ ε₂) := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    norm_num [RealLinePairDegree]

end ClassicalFPP.SectionThree
