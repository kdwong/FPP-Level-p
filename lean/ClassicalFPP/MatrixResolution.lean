import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic

/-! Matrix entries relative to a decomposition of the identity. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]

/-- A finite family of matrices with sum equal to the identity. -/
structure MatrixResolution (ι J : Type*) [Fintype ι] [Fintype J] [DecidableEq J] where
  e : ι → Matrix J J ℂ
  total : ∑ i, e i = 1

namespace MatrixResolution

variable (R : MatrixResolution ι J) {H : Matrix J J ℂ} {d : ι → ℝ}

/-- Left and right multiplication by the grading matrix have the
same prescribed scalar on each summand of the identity. -/
structure Grading (H : Matrix J J ℂ) (d : ι → ℝ) : Prop where
  left : ∀ i, H * R.e i = (d i:ℂ) • R.e i
  right : ∀ i, R.e i * H = (d i:ℂ) • R.e i

/-- The matrix entry with specified row and column summands. -/
def block (i j : ι) : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ where
  toFun X := R.e i * X * R.e j
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a X := by
    simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul]

theorem block_apply (i j : ι) (X : Matrix J J ℂ) :
    R.block i j X = R.e i * X * R.e j := rfl

theorem sum_block (X : Matrix J J ℂ) : ∑ i, ∑ j, R.block i j X = X := by
  simp only [block_apply,← Matrix.mul_sum,R.total,Matrix.mul_one,← Matrix.sum_mul,Matrix.one_mul]

theorem ext_block {X Y : Matrix J J ℂ} (h : ∀ i j, R.block i j X = R.block i j Y) :
    X = Y := by
  rw [← R.sum_block X,← R.sum_block Y]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j

/-- Upper triangularity for the order of decreasing weights. -/
def Upper (d : ι → ℝ) (X : Matrix J J ℂ) : Prop :=
  ∀ i j, d i < d j → R.block i j X = 0

variable {R}

theorem Grading.bracket (h : R.Grading H d) (i j : ι) (X : Matrix J J ℂ) :
    R.block i j ⁅H,X⁆ = ((d i-d j : ℝ):ℂ) • R.block i j X := by
  rw [Ring.lie_def,map_sub,block_apply,block_apply,block_apply,
    ← Matrix.mul_assoc (R.e i) H, h.right,Matrix.smul_mul,Matrix.smul_mul,
    ← Matrix.mul_assoc (R.e i) X H,Matrix.mul_assoc _ H (R.e j),h.left,Matrix.mul_smul,
    Complex.ofReal_sub,sub_smul]

theorem Grading.eigen_block (h : R.Grading H d) {X : Matrix J J ℂ} {c : ℝ}
    (hx : ⁅H,X⁆ = (c:ℂ) • X) (i j : ι) (hne : d i - d j ≠ c) : R.block i j X = 0 := by
  have he := h.bracket i j X
  rw [hx,map_smul] at he
  have hz : (((d i-d j : ℝ):ℂ) - c) • R.block i j X = 0 := by
    rw [sub_smul,he,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (fun e ↦ hne (Complex.ofReal_injective e)))

end MatrixResolution
end ClassicalFPP
