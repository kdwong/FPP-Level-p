import ClassicalFPP.SignedMatrixSpectrum

/-! Simultaneous grading by mutually annihilating tripotents. -/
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

variable (A : ι → (Matrix J J ℂ))
  (hA : ∀ i, A i * A i * A i = A i)
  (ho : ∀ i j, j ≠ i → A i * A j = 0)
include hA ho

/-- The eigenvalues on the paired summands are the two signs of the
chosen heights. The remaining summand has eigenvalue zero. -/
theorem grading (d : ι → ℝ) :
    (resolution A).Grading (∑ i, (d i:ℂ) • A i) (value d) := by
  constructor
  · rintro (_|(i|i))
    · change (∑ i, (d i:ℂ) • A i) * projector A none = ((0:ℝ):ℂ) • _
      rw [Complex.ofReal_zero,zero_smul,Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Matrix.smul_mul,(projector_zero A hA ho i).1,smul_zero]
    · change (∑ j, (d j:ℂ) • A j) * projector A (pos i) = (d i:ℂ) • projector A (pos i)
      rw [Finset.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Matrix.smul_mul,
        (projector_same A hA i).1]
      intro j _ hj
      rw [Matrix.smul_mul,(projector_other A ho i j hj).1,smul_zero]
    change (∑ j, (d j:ℂ) • A j) * projector A (neg i) = ((-d i:ℝ):ℂ) • projector A (neg i)
    rw [Finset.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Matrix.smul_mul,
      (projector_same A hA i).2.2.1,Complex.ofReal_neg,neg_smul,smul_neg]
    intro j _ hj
    rw [Matrix.smul_mul,(projector_other A ho i j hj).2.2.1,smul_zero]
  rintro (_|(i|i))
  · change projector A none * (∑ i, (d i:ℂ) • A i) = ((0:ℝ):ℂ) • _
    rw [Complex.ofReal_zero,zero_smul,Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.mul_smul,(projector_zero A hA ho i).2,smul_zero]
  · change projector A (pos i) * (∑ j, (d j:ℂ) • A j) = (d i:ℂ) • projector A (pos i)
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Matrix.mul_smul,
      (projector_same A hA i).2.1]
    intro j _ hj
    rw [Matrix.mul_smul,(projector_other A ho i j hj).2.1,smul_zero]
  change projector A (neg i) * (∑ j, (d j:ℂ) • A j) = ((-d i:ℝ):ℂ) • projector A (neg i)
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Matrix.mul_smul,
    (projector_same A hA i).2.2.2,Complex.ofReal_neg,neg_smul,smul_neg]
  intro j _ hj
  rw [Matrix.mul_smul,(projector_other A ho i j hj).2.2.2,smul_zero]

end SignedSpectrum
end ClassicalFPP
