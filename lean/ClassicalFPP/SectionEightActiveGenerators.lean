import ClassicalFPP.SectionEightActiveSupport
import ClassicalFPP.SectionEightSymplecticRotations
import ClassicalFPP.SectionEightPlaneFrames

/-! The active split difference and the four compact infinitesimal rotations. -/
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

/-- The orthogonal infinitesimal rotation with a specified symplectic block. -/
def compact (B : Block) : G := fromBlocks (F.extend B) 0 0 (-(F.extend B)ᵀ)

theorem compact_skew (B : Block) : Skew (F.compact B) := by
  unfold Skew
  rw [compact,exchange_blocks,fromBlocks_transpose,transpose_zero,transpose_neg,
    transpose_transpose,fromBlocks_neg,neg_neg,neg_zero]

theorem compact_fixed (B : Block) : signs ι * F.compact B * signs ι = F.compact B := by
  rw [compact,signs_blocks,neg_zero]

theorem symplectic_skew {B : Block} (h : symplecticAdjoint B = -B) :
    Ω * Bᵀ = -(B * Ω) ∧ Bᵀ * Ω = -(Ω * B) := by
  unfold symplecticAdjoint at h
  rw [neg_inj] at h
  constructor
  · conv_rhs => rw [← h]
    rw [Matrix.mul_assoc _ Ω Ω,omega_square,Matrix.mul_neg,Matrix.mul_one,neg_neg]
  conv_rhs => rw [← h]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,omega_square,Matrix.neg_mul,Matrix.one_mul,
    Matrix.neg_mul,neg_neg]

theorem compact_commutes {B : Block} (h : symplecticAdjoint B = -B) :
    F.axis * F.compact B = F.compact B * F.axis := by
  have he : F.form = F.extend Ω := rfl
  rw [axis,compact,F.extend_transpose,he,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.neg_mul,
    Matrix.mul_neg,F.extend_mul,(symplectic_skew h).1,(symplectic_skew h).2,
    F.extend_neg,neg_neg,neg_zero]

theorem project_compact {B : Block} (h : symplecticAdjoint B = -B) :
    F.project (F.compact B) = B := by
  apply F.project_of_columns
  rw [compact,columns,fromBlocks_mul_fromRows,fromRows_mul,F.extend_transpose]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.neg_mul,
    Matrix.mul_neg,neg_zero,neg_neg,F.extend_columns,← Matrix.mul_assoc (F.extend Bᵀ) F.P Ω,
    Matrix.mul_assoc F.P Bᵀ Ω,(symplectic_skew h).2,Matrix.mul_assoc F.P Ω B]

theorem project_turn (i : Fin 4) : F.project (F.compact (turn i)) = turn i :=
  F.project_compact (turn_skew i)

theorem turn_commutator (i : Fin 4) (X : G) :
    F.project (F.compact (turn i) * X - X * F.compact (turn i)) =
      turn i * F.project X - F.project X * turn i := by
  rw [F.project_commutator (F.compact_commutes (turn_skew i)),F.project_turn]

theorem omega_difference : Ω * difference = difference * Ω := by
  simp only [Ω,difference,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,Matrix.mul_neg,neg_zero,add_zero,zero_add]

/-- The difference of the split axes acts by opposite signs on the two
constituent symplectic planes of the positive eigenspace. -/
theorem project_difference :
    F.project (fromBlocks 0 (F.extend (difference * Ω)) (-(F.extend (difference * Ω))) 0) =
      difference := by
  apply F.project_of_columns
  rw [columns,fromBlocks_mul_fromRows,fromRows_mul,Matrix.zero_mul,zero_add,Matrix.mul_neg,
    ← Matrix.mul_assoc,F.extend_columns,Matrix.mul_assoc F.P,Matrix.mul_assoc difference,
    omega_square,Matrix.mul_neg,Matrix.mul_one,Matrix.mul_neg,neg_neg,
    Matrix.neg_mul,F.extend_columns,Matrix.zero_mul,add_zero,Matrix.neg_mul,
    Matrix.mul_assoc F.P Ω difference,omega_difference]

end Frame
end ClassicalFPP.SectionEight.Active
