import ClassicalFPP.SectionThreeCircle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Module

noncomputable section

namespace ClassicalFPP.SectionThree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The circle character of integral degree j with a fixed inducing vector. -/
def rotationMode (j : ℤ) (v : V) (t : ℝ) : V :=
  Complex.exp ((j : ℂ) * (t : ℂ) * Complex.I) • v

theorem rotationMode_deriv (j : ℤ) (v : V) (t : ℝ) :
    deriv (rotationMode j v) t = ((j : ℂ) * Complex.I) • rotationMode j v t := by
  change deriv (fun s : ℝ ↦ Complex.exp ((j : ℂ) * (s : ℂ) * Complex.I) • v) t = _
  have hd := (((((hasDerivAt_id t).ofReal_comp).const_mul (j : ℂ)).mul_const
    Complex.I).cexp.smul_const v).deriv
  simpa only [id_eq, Complex.ofReal_one, mul_one, rotationMode, smul_smul,
    mul_comm, mul_left_comm, mul_assoc] using hd

/-- The linear combination H/2 + iE − iZ/2 of the three real
rank-one differential formulas is the raising operator. -/
theorem rank_one_raising_combination (u : ℂ) (t : ℝ) (v w : V) :
    (1 / 2 : ℂ) • (((u + 1) * (Real.cos (2 * t) : ℂ)) • v +
      (Real.sin (2 * t) : ℂ) • w) +
    Complex.I • ((((u + 1) / 2) * (Real.sin (2 * t) : ℂ)) • v +
      (Real.sin t : ℂ) ^ 2 • w) - (Complex.I / 2) • w =
    Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) •
      (((u + 1) / 2) • v - (Complex.I / 2) • w) := by
  have hcos : (Real.cos (2 * t) : ℂ) = 1 - 2 * (Real.sin t : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul_eq_one_sub t
  have hder : (1 / 2 : ℂ) * (Real.sin (2 * t) : ℂ) +
      Complex.I * (Real.sin t : ℂ) ^ 2 - Complex.I / 2 =
      ((Real.cos (2 * t) : ℂ) + (Real.sin (2 * t) : ℂ) * Complex.I) *
        (-(Complex.I / 2)) := by
    rw [hcos]
    ring_nf
    simp [Complex.I_sq] <;> ring
  rw [Complex.exp_ofReal_mul_I]
  calc
    _ = (((Real.cos (2 * t) : ℂ) + (Real.sin (2 * t) : ℂ) * Complex.I) *
          ((u + 1) / 2)) • v +
        ((1 / 2 : ℂ) * (Real.sin (2 * t) : ℂ) +
          Complex.I * (Real.sin t : ℂ) ^ 2 - Complex.I / 2) • w := by module
    _ = _ := by rw [hder]; module

/-- The raising coefficient on the actual real-parameter circle mode. -/
theorem rank_one_raising_rotationMode (u : ℂ) (j : ℤ) (v : V) (t : ℝ) :
    Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) •
      (((u + 1) / 2) • rotationMode j v t -
        (Complex.I / 2) • deriv (rotationMode j v) t) =
      ((u + (j : ℂ) + 1) / 2) • rotationMode (j + 2) v t := by
  have hcoeff : (u + 1) / 2 - (Complex.I / 2) * ((j : ℂ) * Complex.I) =
      (u + (j : ℂ) + 1) / 2 := by
    ring_nf
    simp [Complex.I_sq] <;> ring
  have hexp : Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((j : ℂ) * (t : ℂ) * Complex.I) =
        Complex.exp (((j + 2 : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [rotationMode_deriv, smul_smul, ← sub_smul, hcoeff]
  simp only [rotationMode, smul_smul]
  rw [show Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) *
      (((u + (j : ℂ) + 1) / 2) * Complex.exp ((j : ℂ) * (t : ℂ) * Complex.I)) =
      ((u + (j : ℂ) + 1) / 2) *
        (Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((j : ℂ) * (t : ℂ) * Complex.I)) by ring, hexp]

end ClassicalFPP.SectionThree
