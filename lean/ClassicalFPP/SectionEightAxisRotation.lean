import ClassicalFPP.SectionEightActiveGenerators

/-! A full infinitesimal rotation of two paired coordinate planes. -/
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


def axisTurn : Block := fromBlocks 0 1 (-1) 0

theorem axisTurn_transpose : axisTurnᵀ = -axisTurn := by
  simp [axisTurn,fromBlocks_transpose,fromBlocks_neg]

theorem axisTurn_square : axisTurn * axisTurn = -1 := by
  rw [axisTurn,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add]
  rw [← Matrix.fromBlocks_one (l := Fin 2) (m := Fin 2),fromBlocks_neg,neg_zero]

theorem axisTurn_omega : axisTurn * Ω = Ω * axisTurn := by
  simp [axisTurn,Ω,fromBlocks_multiply]

theorem axisTurn_difference : axisTurn * difference = -(difference * axisTurn) := by
  simp [axisTurn,difference,fromBlocks_multiply,fromBlocks_neg]

namespace Frame
variable (F : Frame ι)
local notation "K" => F.compact axisTurn
local notation "H" => fromBlocks (0 : M) (F.extend (difference * Ω)) (-(F.extend (difference * Ω))) (0 : M)

theorem axisTurn_compact : (K) = fromBlocks (F.extend axisTurn) 0 0 (F.extend axisTurn) := by
  rw [compact,F.extend_transpose,axisTurn_transpose,F.extend_neg,neg_neg]

theorem axisTurn_sum : (K) * F.axis = F.axis * (K) := by
  rw [axisTurn_compact,axis,show F.form = F.extend Ω from rfl,
    fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_neg,zero_add,
    add_zero,F.extend_mul,axisTurn_omega,neg_zero]

theorem axisTurn_anticommutes : (K) * H = -(H * (K)) := by
  have he : axisTurn * (difference * Ω) = -(difference * Ω * axisTurn) := by
    rw [← Matrix.mul_assoc,axisTurn_difference,Matrix.neg_mul,Matrix.mul_assoc,
      axisTurn_omega,← Matrix.mul_assoc]
  rw [axisTurn_compact,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_neg]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_neg,zero_add,
    add_zero,F.extend_mul,he,F.extend_neg,neg_neg,neg_zero]

theorem axisTurn_twice : (K) * (K) * H = -(H) := by
  rw [axisTurn_compact,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,F.extend_mul,axisTurn_square]
  rw [fromBlocks_multiply,fromBlocks_neg]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_neg,
    F.extend_mul,Matrix.neg_mul,Matrix.one_mul,F.extend_neg,neg_zero,neg_neg]

end Frame
end ClassicalFPP.SectionEight.Active
