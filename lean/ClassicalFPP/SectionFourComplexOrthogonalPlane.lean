import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two components of the complex orthogonal group in dimension two. -/

noncomputable section

open Matrix
open scoped Matrix

namespace ClassicalFPP.SectionFour

/-- In the original orthonormal coordinates an orthogonal plane point
is a diagonal sign followed by a circle point. The diagonal sign is
the determinant on the second axis. -/
theorem zeroSignWall_orthogonalPlane_factor
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.transpose * X = 1) :
    ∃ z : ℂˣ,
      let a := ((z : ℂ) + (↑z⁻¹ : ℂ)) / 2
      let b := (-Complex.I) * ((z : ℂ) - (↑z⁻¹ : ℂ)) / 2
      X = !![a, b; -X.det * b, X.det * a] := by
  let x := X 0 0
  let y := X 0 1
  let s := X 1 0
  let t := X 1 1
  let δ := X.det
  have hδ : δ * δ = 1 := by
    have h := congrArg Matrix.det hX
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hd : δ = x * t - y * s := Matrix.det_fin_two X
  have h₀ : x * x + s * s = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) hX
    simpa [x, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h
  have h₁ : y * y + t * t = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1) hX
    simpa [y, t, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h
  have h₂ : x * y + s * t = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) hX
    simpa [x, y, s, t, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h
  have ht : t = δ * x := by
    rw [hd]
    linear_combination s * h₂ - t * h₀
  have hs : s = -δ * y := by
    rw [hd]
    linear_combination t * h₂ - s * h₁
  have hnorm : x * x + y * y = 1 := by
    rw [hs] at h₀
    linear_combination h₀ - y * y * hδ
  have hu : (x + Complex.I * y) * (x - Complex.I * y) = 1 := by
    rw [show (x + Complex.I * y) * (x - Complex.I * y) =
        x * x - Complex.I ^ 2 * (y * y) by ring, Complex.I_sq]
    simpa using hnorm
  let z : ℂˣ := ⟨x + Complex.I * y, x - Complex.I * y, hu, by rw [mul_comm]; exact hu⟩
  refine ⟨z, ?_⟩
  have ha : ((z : ℂ) + (↑z⁻¹ : ℂ)) / 2 = x := by
    change (x + Complex.I * y + (x - Complex.I * y)) / 2 = x
    ring
  have hb : (-Complex.I) * ((z : ℂ) - (↑z⁻¹ : ℂ)) / 2 = y := by
    change (-Complex.I) * (x + Complex.I * y - (x - Complex.I * y)) / 2 = y
    calc
      _ = -(Complex.I ^ 2) * y := by ring
      _ = y := by simp [Complex.I_sq]
  rw [ha, hb]
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact hs | exact ht | rfl

end ClassicalFPP.SectionFour
