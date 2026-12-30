import ClassicalFPP.SectionEightActiveInvolution
import ClassicalFPP.AdjointSquareSupport

/-! The support and normalization of the active two-plane orbit. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "G" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ

namespace Frame
variable (F : Frame ι)

/-- The compact coroot equal to the sum of the two compact plane coroots. -/
def coroot : G := fromBlocks F.support 0 0 (-F.support)

theorem support_idempotent : F.support * F.support = F.support := by
  rw [support,Matrix.mul_assoc F.P F.Pᵀ,← Matrix.mul_assoc F.Pᵀ F.P,F.orthogonal,
    Matrix.one_mul]

theorem coroot_square : F.coroot * F.coroot = F.axis * F.axis := by
  rw [F.axis_square,coroot,fromBlocks_multiply]
  simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.zero_mul,Matrix.mul_zero,
    neg_neg,neg_zero,add_zero,zero_add,F.support_idempotent]

theorem coroot_cube : F.coroot * F.coroot * F.coroot = F.coroot := by
  rw [F.coroot_square,F.axis_square,coroot,fromBlocks_multiply]
  simp only [Matrix.mul_neg,Matrix.zero_mul,Matrix.mul_zero,neg_zero,add_zero,
    zero_add,F.support_idempotent]

theorem active_support (X : G)
    (hx : F.coroot * (F.coroot*X-X*F.coroot) - (F.coroot*X-X*F.coroot)*F.coroot =
      (4:ℂ) • X) : F.axis * F.axis * X = X := by
  rw [← F.coroot_square]
  exact support_of_adjoint_square F.coroot X F.coroot_cube hx

theorem project_of_columns {X : G} {B : Block} (h : X * F.columns = F.columns * B) :
    F.project X = B := by
  rw [F.project_apply,Matrix.mul_assoc,h,← Matrix.mul_assoc,F.columns_gram,
    Matrix.smul_mul,Matrix.one_mul,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

/-- Extending a block by zero outside the two planes. -/
def extend (B : Block) : M := F.P * B * F.Pᵀ

theorem extend_mul (B D : Block) : F.extend B * F.extend D = F.extend (B*D) := by
  rw [extend,extend,extend,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ F.Pᵀ F.P,
    F.orthogonal,Matrix.mul_one,Matrix.mul_assoc F.P B D]

theorem extend_columns (B : Block) : F.extend B * F.P = F.P * B := by
  rw [extend,Matrix.mul_assoc,F.orthogonal,Matrix.mul_one]

theorem extend_transpose (B : Block) : (F.extend B)ᵀ = F.extend Bᵀ := by
  rw [extend,extend,transpose_mul,transpose_transpose,transpose_mul,Matrix.mul_assoc]

theorem extend_trace (B : Block) : (F.extend B).trace = B.trace := by
  rw [extend,trace_mul_comm,← Matrix.mul_assoc,F.orthogonal,Matrix.one_mul]

theorem extend_neg (B : Block) : F.extend (-B) = -F.extend B := by
  rw [extend,extend,Matrix.mul_neg,Matrix.neg_mul]

end Frame
end ClassicalFPP.SectionEight.Active
