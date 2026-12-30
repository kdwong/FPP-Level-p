import ClassicalFPP.SignedMatrixSpectrum

/-! Paired entries in an orthogonal Lie algebra. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SignedSpectrum

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

variable (Q : (Matrix J J ℂ)) (hQ : Q * Q = 1)

include hQ in
private theorem involution_mul (X Y : M) :
    Q * (X * Y) * Q = Q * X * Q * (Q * Y * Q) := by
  rw [Matrix.mul_assoc (Q * X) Q,← Matrix.mul_assoc Q (Q * Y),← Matrix.mul_assoc Q Q,
    hQ,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

variable (A : ι → (Matrix J J ℂ)) (hA : ∀ i, Q * A i * Q = -(A i)ᵀ)
include hQ hA

/-- The two projectors at opposite weights are adjoint to one another
for the symmetric form with matrix $Q$. -/
theorem opposite_projector (i : ι) :
    Q * projector A (pos i) * Q = (projector A (neg i))ᵀ := by
  simp only [pos,neg,projector,Matrix.mul_smul,Matrix.smul_mul,transpose_smul,
    Matrix.mul_add,Matrix.add_mul,involution_mul Q hQ (A i) (A i),hA,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,transpose_add,transpose_neg,transpose_mul,sub_eq_add_neg]

/-- On a skew-adjoint matrix the vanishing of a positive entry
implies the vanishing of its paired negative entry. -/
theorem opposite_zero (i j : ι) (Y : M) (hy : Q * Y * Q = -Yᵀ)
    (h : (resolution A).block (pos i) (pos j) Y = 0) :
    (resolution A).block (neg j) (neg i) Y = 0 := by
  change projector A (pos i) * Y * projector A (pos j) = 0 at h
  have he := congrArg (fun X : M ↦ Q * X * Q) h
  rw [involution_mul Q hQ,involution_mul Q hQ (projector A (pos i)) Y,
    opposite_projector Q hQ A hA,opposite_projector Q hQ A hA,hy,Matrix.mul_zero,
    Matrix.zero_mul,Matrix.mul_neg,Matrix.neg_mul,neg_eq_zero,
    ← transpose_mul,← transpose_mul,← Matrix.mul_assoc] at he
  change projector A (neg j) * Y * projector A (neg i) = 0
  exact Matrix.transpose_injective (he.trans Matrix.transpose_zero.symm)

end SignedSpectrum
end ClassicalFPP
