import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Odd powers of a linear combination of disjoint split axes. -/
noncomputable section
open Matrix
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 2000

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

/-- Let $E,F$ be opposite root vectors on one two-dimensional plane.
Only the axis of this plane can contribute to the trace of $E$ against
an odd power of the sum of all axes. -/
theorem odd_trace_power (A : ι → M) (x : ι → ℂ) (i : ι) (E F : M)
    (hE : E * A i = E * F) (hF : F * A i = F * E)
    (he : ∀ j, j ≠ i → E * A j = 0) (hf : ∀ j, j ≠ i → F * A j = 0)
    (ht : E * F * E = E) (hr : (E * F).trace = 2) (k : ℕ) :
    (E * (∑ j, x j • A j)^(2*k+1)).trace = 2 * (x i)^(2*k+1) := by
  classical
  let T := ∑ j, x j • A j
  have hev : E * T = x i • (E * F) := by
    unfold T
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · rw [Matrix.mul_smul,hE]
    · intro j _ hj
      rw [Matrix.mul_smul,he j hj,smul_zero]
    simp
  have hfv : F * T = x i • (F * E) := by
    unfold T
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · rw [Matrix.mul_smul,hF]
    · intro j _ hj
      rw [Matrix.mul_smul,hf j hj,smul_zero]
    simp
  have hs : E * T^2 = (x i)^2 • E := by
    rw [sq,← Matrix.mul_assoc,hev,Matrix.smul_mul,Matrix.mul_assoc,hfv,
      Matrix.mul_smul,← Matrix.mul_assoc,ht,smul_smul,sq]
  have hp (d : ℕ) : E * T^(2*d+1) = (x i)^(2*d+1) • (E * F) := by
    induction d with
    | zero => simpa using hev
    | succ d ih =>
      rw [show 2*(d+1)+1 = 2+(2*d+1) by omega,pow_add,pow_add (x i),
        ← Matrix.mul_assoc,hs,Matrix.smul_mul,ih,smul_smul]
  change (E * T^(2*k+1)).trace = _
  rw [hp,trace_smul,hr,smul_eq_mul,mul_comm]

end ClassicalFPP
