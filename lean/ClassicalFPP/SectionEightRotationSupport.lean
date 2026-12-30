import ClassicalFPP.SectionEightActiveGenerators

/-! A compact rotation acts trivially on all other planes. -/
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

theorem support_extend (B : Block) : F.support * F.extend B = F.extend B := by
  have h : F.extend 1 = F.support := by rw [extend,Matrix.mul_one,support]
  rw [← h,F.extend_mul,Matrix.one_mul]

theorem compact_support (B : Block) :
    F.axis * F.axis * F.compact B = F.compact B := by
  rw [F.axis_square,compact,F.extend_transpose,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,add_zero,zero_add,
    F.support_extend,neg_zero]

theorem turn_right_support (i : Fin 4) :
    F.compact (turn i) * (F.axis * F.axis) = F.compact (turn i) := by
  have h := F.compact_commutes (turn_skew i)
  rw [← Matrix.mul_assoc,← h,Matrix.mul_assoc,← h,← Matrix.mul_assoc,F.compact_support]

theorem turn_disjoint (i : Fin 4) (X : G) (hl : F.axis * X = 0) (hr : X * F.axis = 0) :
    F.compact (turn i) * X = 0 ∧ X * F.compact (turn i) = 0 := by
  constructor
  · rw [← F.turn_right_support i,Matrix.mul_assoc,Matrix.mul_assoc F.axis F.axis X,
      hl,Matrix.mul_zero,Matrix.mul_zero]
  rw [← F.compact_support (turn i),← Matrix.mul_assoc,← Matrix.mul_assoc,
    hr,Matrix.zero_mul,Matrix.zero_mul]

end Frame
end ClassicalFPP.SectionEight.Active
