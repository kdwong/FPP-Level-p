import SharedGK.Modules.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reflection of a rectangular real matrix in a moving hyperplane. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 2400

namespace ClassicalFPP.OrthogonalReflection

variable {I J : Type} [Fintype I]

/-- Orthogonal reflection of a column in the hyperplane normal to w. -/
def reflected (w x : I → ℝ) : I → ℝ :=
  x - (2 * (w ⬝ᵥ x) / (w ⬝ᵥ w)) • w

/-- The logarithmic derivative of the reflection when w varies with
velocity v. -/
def velocity (w v : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ (2 / (w ⬝ᵥ w)) * (v i * w j - w i * v j)

theorem velocity_skew (w v : I → ℝ) : (velocity w v)ᵀ = -velocity w v := by
  ext i j
  simp only [velocity,transpose_apply,of_apply,Matrix.neg_apply]
  ring

theorem velocity_apply (w v x : I → ℝ) (i : I) :
    (∑ j, velocity w v i j * x j) =
      2 / (w ⬝ᵥ w) * (v i * (w ⬝ᵥ x) - w i * (v ⬝ᵥ x)) := by
  simp only [velocity,of_apply,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem reflected_derivative (w : ℝ → I → ℝ) (v x : I → ℝ) (s : ℝ)
    (hw : w s ≠ 0) (hd : ∀ i, HasDerivAt (fun t ↦ w t i) (v i) s) (i : I) :
    HasDerivAt (fun t ↦ reflected (w t) x i)
      (∑ j, velocity (w s) v i j * reflected (w s) x j) s := by
  have hz : w s ⬝ᵥ w s ≠ 0 := mt dotProduct_self_eq_zero.mp hw
  have ha : HasDerivAt (fun t ↦ w t ⬝ᵥ x) (v ⬝ᵥ x) s :=
    HasDerivAt.fun_sum (fun j _ ↦ (hd j).mul_const (x j))
  have hb : HasDerivAt (fun t ↦ w t ⬝ᵥ w t) (v ⬝ᵥ w s + w s ⬝ᵥ v) s := by
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (fun j _ ↦ (hd j).mul (hd j))
  have h := (hasDerivAt_const s (x i)).sub
    ((((ha.const_mul (2 : ℝ)).div hb hz).mul (hd i)))
  rw [velocity_apply]
  unfold reflected
  rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  rw [dotProduct_comm (w s) v] at h
  simp only [smul_eq_mul]
  convert h using 1 <;> try rfl
  try simp only [Pi.div_apply,Pi.mul_apply]
  field_simp
  ring

/-- Reflect every column in the same hyperplane. -/
def reflectMatrix (w : I → ℝ) (M : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ reflected w (fun k ↦ M k j) i

theorem reflectMatrix_fixed {w : I → ℝ} (M : Matrix I J ℝ)
    (h : ∀ j, w ⬝ᵥ (fun k ↦ M k j) = 0) : reflectMatrix w M = M := by
  ext i j
  simp [reflectMatrix,reflected,h]

end ClassicalFPP.OrthogonalReflection
