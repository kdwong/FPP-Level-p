import ClassicalFPP.ComplexRankOneCorrection

/-! Coordinates of the two noncompact rows and their compact brackets. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

variable [Fintype ι] {L} {X : g}

theorem InPositive.eval (h : L.InPositive X) (Y : g) :
    B X Y = B F X * B E Y + ∑ i, B (L.fp i) X * B (L.ep i) Y := by
  unfold InPositive at h
  conv_lhs => rw [h]
  simp only [map_add,map_smul,map_sum,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,smul_eq_mul]

theorem InNegative.eval (h : L.InNegative X) (Y : g) :
    B X Y = B E X * B F Y + ∑ i, B (L.ep i) X * B (L.fp i) Y := by
  unfold InNegative at h
  conv_lhs => rw [h]
  simp only [map_add,map_smul,map_sum,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,smul_eq_mul]

theorem InPositive.bracket (h : L.InPositive X) (Y : g) :
    B ⁅X,F⁆ Y = B F X * B H Y + ∑ i, B (L.fp i) X * B (P i) Y := by
  unfold InPositive at h
  conv_lhs => rw [h]
  simp only [add_lie,sum_lie,smul_lie,map_add,map_smul,map_sum,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,coroot,down]

theorem InNegative.bracket (h : L.InNegative X) (Y : g) :
    B ⁅E,X⁆ Y = B E X * B H Y + ∑ i, B (L.ep i) X * B (Q i) Y := by
  unfold InNegative at h
  conv_lhs => rw [h]
  simp only [LieRing.lie_add,lie_sum,LieAlgebra.lie_smul,map_add,map_smul,map_sum,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,coroot,up]

variable (L)

theorem defect_eq (Y : g) : L.defect Y = B H Y + (B F Y - B E Y) := by
  simp only [defect,axialRoot,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]

theorem downDefect_eq (Y : g) (i : ι) :
    L.downDefect i Y = B (Q i) Y + B (L.fp i) Y := by
  simp only [downDefect,upperRoot,map_add,LinearMap.add_apply]

theorem upDefect_eq (Y : g) (i : ι) :
    L.upDefect i Y = B (P i) Y - B (L.ep i) Y := by
  simp only [upDefect,lowerRoot,map_sub,LinearMap.sub_apply]

end ComplexRankOne
end ClassicalFPP
