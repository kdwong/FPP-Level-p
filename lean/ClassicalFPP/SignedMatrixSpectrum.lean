import ClassicalFPP.MatrixResolution
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Abel

/-! The three eigenspaces of a family of mutually annihilating tripotents. -/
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

/-- An index for the simultaneous eigenspaces of the split axes. -/
abbrev Index (ι : Type*) := Option (ι ⊕ ι)
def pos (i : ι) : Index ι := some (.inl i)
def neg (i : ι) : Index ι := some (.inr i)

def value (d : ι → ℝ) : Index ι → ℝ
  | none => 0
  | some (.inl i) => d i
  | some (.inr i) => -d i

variable (A : ι → (Matrix J J ℂ))
def projector : Index ι → M
  | none => 1 - ∑ i, A i * A i
  | some (.inl i) => (2:ℂ)⁻¹ • (A i * A i + A i)
  | some (.inr i) => (2:ℂ)⁻¹ • (A i * A i - A i)

theorem projector_sum (i : ι) : projector A (pos i) + projector A (neg i) = A i * A i := by
  change (2:ℂ)⁻¹ • (A i * A i + A i) + (2:ℂ)⁻¹ • (A i * A i - A i) = _
  rw [← smul_add,show A i * A i + A i + (A i * A i - A i) = A i * A i + A i * A i by abel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

def resolution : MatrixResolution (Index ι) J where
  e := projector A
  total := by
    rw [Fintype.sum_option,Fintype.sum_sum_type,← Finset.sum_add_distrib]
    change 1 - (∑ i, A i * A i) + ∑ i, (projector A (pos i) + projector A (neg i)) = _
    simp only [projector_sum,sub_add_cancel]

variable (hA : ∀ i, A i * A i * A i = A i)
  (ho : ∀ i j, j ≠ i → A i * A j = 0)

include hA ho in
theorem projector_zero (i : ι) :
    A i * projector A none = 0 ∧ projector A none * A i = 0 := by
  have ha : A i * (∑ j, A j * A j) = A i := by
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · rw [← Matrix.mul_assoc,hA]
    · intro j _ hj
      rw [← Matrix.mul_assoc,ho i j hj,Matrix.zero_mul]
    simp
  have hb : (∑ j, A j * A j) * A i = A i := by
    rw [Finset.sum_mul,Finset.sum_eq_single i]
    · exact hA i
    · intro j _ hj
      rw [Matrix.mul_assoc,ho j i hj.symm,Matrix.mul_zero]
    simp
  simp only [projector,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
    ha,hb,sub_self,and_self]

include ho in
theorem projector_other (i j : ι) (h : j ≠ i) :
    A j * projector A (pos i) = 0 ∧ projector A (pos i) * A j = 0 ∧
    A j * projector A (neg i) = 0 ∧ projector A (neg i) * A j = 0 := by
  have he : A j * (A i * A i) = 0 := by rw [← Matrix.mul_assoc,ho j i h.symm,Matrix.zero_mul]
  have hf : A i * A i * A j = 0 := by rw [Matrix.mul_assoc,ho i j h,Matrix.mul_zero]
  simp only [pos,neg,projector,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_add,Matrix.add_mul,he,hf,ho i j h,ho j i h.symm,zero_add,sub_self,smul_zero,and_self]

include hA in
theorem projector_same (i : ι) :
    A i * projector A (pos i) = projector A (pos i) ∧
    projector A (pos i) * A i = projector A (pos i) ∧
    A i * projector A (neg i) = -projector A (neg i) ∧
    projector A (neg i) * A i = -projector A (neg i) := by
  have he : A i * (A i * A i) = A i := by rw [← Matrix.mul_assoc,hA]
  simp only [pos,neg,projector,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_add,Matrix.add_mul,he,hA,add_comm (A i) (A i * A i),← smul_neg,neg_sub,and_self]

end SignedSpectrum
end ClassicalFPP
