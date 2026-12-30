import ClassicalFPP.SectionEightSymplecticBlock
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The positive eigenspace of the sum of two split axes in the
defining orthogonal representation. -/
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

/-- Four mutually orthogonal coordinate vectors. -/
structure Frame (ι : Type) [Fintype ι] where
  P : Matrix ι Four ℂ
  orthogonal : Pᵀ * P = 1

namespace Frame
variable (F : Frame ι)

/-- The sum of the two area forms and the projector on their support. -/
def form : M := F.P * Ω * F.Pᵀ
def support : M := F.P * F.Pᵀ

theorem form_transpose : F.formᵀ = -F.form := by
  rw [form,transpose_mul,transpose_transpose,transpose_mul,omega_transpose,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

theorem form_action : F.form * F.P = F.P * Ω := by
  rw [form,Matrix.mul_assoc,F.orthogonal,Matrix.mul_one]

theorem form_square : F.form * F.form = -F.support := by
  conv_rhs => rw [support]
  conv_lhs => rhs; rw [form]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,F.form_action,Matrix.mul_assoc F.P Ω Ω,
    omega_square,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul]

def axis : G := fromBlocks 0 F.form (-F.form) 0

theorem axis_square : F.axis * F.axis = fromBlocks F.support 0 0 F.support := by
  rw [axis,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,Matrix.neg_mul,F.form_square,
    neg_zero,neg_neg,zero_add,add_zero]

/-- The columns of this matrix span the positive eigenspace. -/
def columns : Matrix (ι ⊕ ι) Four ℂ := fromRows F.P (-(F.P * Ω))

theorem columns_transpose : F.columnsᵀ = fromCols F.Pᵀ (Ω * F.Pᵀ) := by
  rw [columns,transpose_fromRows,transpose_neg,transpose_mul,omega_transpose,
    Matrix.neg_mul,neg_neg]

theorem columns_gram : F.columnsᵀ * F.columns = (2:ℂ) • (1:Block) := by
  rw [F.columns_transpose,columns,fromCols_mul_fromRows,F.orthogonal,Matrix.mul_neg,
    ← Matrix.mul_assoc,Matrix.mul_assoc Ω F.Pᵀ F.P,F.orthogonal,Matrix.mul_one,
    omega_square,neg_neg,two_smul]

theorem columns_projector : F.columns * F.columnsᵀ = F.axis * F.axis + F.axis := by
  rw [F.columns_transpose,columns,fromRows_mul_fromCols,F.axis_square,axis,fromBlocks_add]
  have h : F.P * Ω * (Ω * F.Pᵀ) = -F.support := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc F.P Ω Ω,omega_square,Matrix.mul_neg,
      Matrix.mul_one,Matrix.neg_mul,support]
  simp only [Matrix.neg_mul,h,neg_neg,add_zero,zero_add]
  rw [← Matrix.mul_assoc]
  rfl

theorem axis_columns : F.axis * F.columns = F.columns := by
  rw [axis,columns,fromBlocks_mul_fromRows]
  rw [Matrix.zero_mul,zero_add,Matrix.mul_neg,← Matrix.mul_assoc,F.form_action,
    Matrix.mul_assoc,omega_square,Matrix.mul_neg,Matrix.mul_one,neg_neg,
    Matrix.neg_mul,F.form_action,Matrix.zero_mul,add_zero]

/-- The component on the positive eigenspace, in its four coordinates. -/
def project : G →ₗ[ℂ] Block where
  toFun X := (2:ℂ)⁻¹ • (F.columnsᵀ * X * F.columns)
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul' t X := by rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm,RingHom.id_apply]

theorem project_apply (X : G) :
    F.project X = (2:ℂ)⁻¹ • (F.columnsᵀ * X * F.columns) := rfl

theorem project_one : F.project 1 = 1 := by
  rw [F.project_apply,Matrix.mul_one,F.columns_gram,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem project_axis : F.project F.axis = 1 := by
  rw [F.project_apply,Matrix.mul_assoc,F.axis_columns,F.columns_gram,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end Frame
end ClassicalFPP.SectionEight.Active
