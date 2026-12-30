import ClassicalFPP.FixedEigencomponents
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The centralizer of a regular sum of disjoint matrices. -/
noncomputable section
open Matrix
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

/-- If the matrices $A_i$ satisfy $A_i^3=A_i$ and annihilate one another,
a matrix commuting with their weighted sum commutes with each $A_i$,
provided that the weights are nonzero with distinct squares. -/
theorem commutes_disjoint_matrices (A : ι → M) (d : ι → ℂ)
    (hd : ∀ i, d i ≠ 0) (hs : Function.Injective (fun i ↦ (d i)^2))
    (hA : ∀ i, A i * A i * A i = A i) (ho : ∀ i j, j ≠ i → A i * A j = 0)
    (X : M) (hx : X * (∑ i, d i • A i) = (∑ i, d i • A i) * X) (i : ι) :
    X * A i = A i * X := by
  classical
  let S := ∑ i, d i • A i
  let D : Module.End ℂ M := LinearMap.mulRight ℂ (S^2)
  let f : Module.End ℂ M := LinearMap.id + (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X)
  have he : X * S^2 = S^2 * X := (Commute.pow_right (show Commute X S from hx) 2).eq
  have hf (Y : M) : D (f Y) = f (D Y) := by
    change (Y + (X*Y-Y*X))*S^2 = Y*S^2 + (X*(Y*S^2)-(Y*S^2)*X)
    rw [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,he,Matrix.mul_assoc]
  have hw (j : ι) : D (A j) = (d j)^2 • A j := by
    have ht : A j * S = d j • (A j * A j) := by
      unfold S
      rw [Finset.mul_sum,Finset.sum_eq_single j]
      · rw [Matrix.mul_smul]
      · intro k _ hk
        rw [Matrix.mul_smul,ho j k hk,smul_zero]
      simp
    change A j * S^2 = _
    rw [sq,← Matrix.mul_assoc,ht,Matrix.smul_mul,Matrix.mul_assoc,ht,Matrix.mul_smul,
      ← Matrix.mul_assoc,hA,smul_smul,sq]
  have ht : f S = S := by
    change S + (X*S-S*X) = S
    rw [sub_eq_zero.mpr hx,add_zero]
  have h := fixed_eigencomponents D f hf A _ d hs hw ht i (hd i)
  change A i + (X*A i-A i*X) = A i at h
  exact sub_eq_zero.mp (add_eq_left.mp h)

end ClassicalFPP
