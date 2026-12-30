import ClassicalFPP.SectionEightActiveProjection

/-! The Cartan involution becomes minus the symplectic adjoint on
the positive eigenspace of the sum of two split generators. -/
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

/-- The defining involution with signs $+1$ and $-1$ on the two rows. -/
def signs (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks 1 0 0 (-1)

theorem signs_transpose : (signs ι)ᵀ = signs ι := by
  rw [signs,fromBlocks_transpose,transpose_zero,transpose_neg,transpose_one]

theorem signs_blocks (A B C D : M) :
    signs ι * fromBlocks A B C D * signs ι = fromBlocks A (-B) (-C) D := by
  simp only [signs,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,neg_neg]

namespace Frame
variable (F : Frame ι)
local notation "S" => signs ι
local notation "Q" => exchange ι

theorem signs_columns : S * F.columns = Q * F.columns * Ω := by
  rw [signs,exchange,columns,fromBlocks_mul_fromRows,fromBlocks_mul_fromRows,fromRows_mul]
  simp only [Matrix.one_mul,Matrix.zero_mul,zero_add,neg_zero,add_zero,Matrix.neg_mul,neg_neg,
    Matrix.mul_assoc F.P Ω Ω,omega_square,Matrix.mul_neg,Matrix.mul_one]

theorem columns_signs : F.columnsᵀ * S = -(Ω * F.columnsᵀ * Q) := by
  have h := congrArg Matrix.transpose F.signs_columns
  rw [transpose_mul,signs_transpose,transpose_mul,omega_transpose,transpose_mul,
    exchange_transpose,Matrix.neg_mul,← Matrix.mul_assoc] at h
  exact h

theorem project_signs {X : G} (h : Skew X) :
    F.project (S * X * S) = -symplecticAdjoint (F.project X) := by
  unfold Skew at h
  have ht : F.columnsᵀ * (S * X * S) * F.columns =
      Ω * (F.columnsᵀ * X * F.columns)ᵀ * Ω := by
    calc
      _ = (F.columnsᵀ * S) * X * (S * F.columns) := by simp only [Matrix.mul_assoc]
      _ = -(Ω * F.columnsᵀ * (Q * X * Q) * F.columns * Ω) := by
        rw [F.columns_signs,F.signs_columns]
        simp only [Matrix.neg_mul,Matrix.mul_assoc]
      _ = _ := by
        rw [h,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,neg_neg,
          transpose_mul,transpose_mul,transpose_transpose]
        simp only [Matrix.mul_assoc]
  rw [symplecticAdjoint,neg_neg,F.project_apply,F.project_apply,ht,
    transpose_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem project_noncompact {X : G} (hx : Skew X) (h : S * X * S = -X)
    (ht : (F.axis * X).trace = 0) : F.project X ∈ traceless := by
  have he := F.project_signs hx
  rw [h,map_neg,neg_inj] at he
  exact ⟨(adjoint_eq_self_iff _).mp he.symm,
    (mul_eq_zero.mp ((F.trace_project hx).trans ht)).resolve_left (by norm_num)⟩

end Frame
end ClassicalFPP.SectionEight.Active
