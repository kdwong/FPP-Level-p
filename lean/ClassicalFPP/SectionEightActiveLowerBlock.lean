import ClassicalFPP.SectionEightActiveProjection
import ClassicalFPP.SectionEightPlaneFrames

/-! Detection of the descending entry in the positive eigenspace. -/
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

private theorem coordinate_zero {X : G} (h : F.project X = 0) :
    (F.axis * F.axis + F.axis) * X * (F.axis * F.axis + F.axis) = 0 := by
  have he := F.project_twice X
  rw [h,smul_zero] at he
  rw [← F.columns_projector,Matrix.mul_assoc F.columns F.columnsᵀ X,
    Matrix.mul_assoc,← Matrix.mul_assoc (F.columnsᵀ * X) F.columns,← he,
    Matrix.zero_mul,Matrix.mul_zero]

private theorem positive_block {X E B : G} (he : E * F.axis = E) (hb : F.axis * B = B)
    (hx : F.project X = 0) : E * X * B = 0 := by
  let Q := F.axis * F.axis + F.axis
  have h₁ : E * Q = (2:ℂ) • E := by
    rw [show Q = F.axis * F.axis + F.axis from rfl,Matrix.mul_add,
      ← Matrix.mul_assoc,he,he,two_smul]
  have h₂ : Q * B = (2:ℂ) • B := by
    rw [show Q = F.axis * F.axis + F.axis from rfl,Matrix.add_mul,Matrix.mul_assoc,hb,hb,two_smul]
  have h : E * Q * X * (Q * B) = 0 := by
    rw [Matrix.mul_assoc E Q,Matrix.mul_assoc E,← Matrix.mul_assoc (Q * X) Q,
      F.coordinate_zero hx,Matrix.zero_mul,Matrix.mul_zero]
  rw [h₁,h₂,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul] at h
  exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))).resolve_left
    (by norm_num)

private theorem lower_zero (Z : Block) (hz : Z.toBlocks₂₁ = 0) :
    (1 - difference) * Z * (1 + difference) = 0 := by
  conv_lhs => arg 1; arg 2; rw [← Matrix.fromBlocks_toBlocks Z]
  rw [difference,← Matrix.fromBlocks_one (l := Fin 2) (m := Fin 2)]
  simp only [sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,fromBlocks_multiply,hz,neg_zero,neg_neg,
    add_neg_cancel,zero_add,add_zero,Matrix.zero_mul,Matrix.mul_zero,fromBlocks_zero]

/-- If the lower off-diagonal block of the positive projection vanishes,
then the entry from the first positive plane to the second vanishes. -/
theorem positive_lower {H X E B : G} (he : E * F.axis = E) (hb : F.axis * B = B)
    (he' : E * H = -E) (hb' : H * B = B) (hc : F.axis * H = H * F.axis)
    (hd : F.project H = difference) (hx : (F.project X).toBlocks₂₁ = 0) :
    E * X * B = 0 := by
  have hp : F.project ((1-H) * X * (1+H)) = 0 := by
    have hl : F.axis * (1-H) = (1-H) * F.axis := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,hc]
    have hr : F.axis * (1+H) = (1+H) * F.axis := by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,hc]
    rw [F.project_mul_right _ hr,F.project_mul_left hl,map_sub,map_add,F.project_one,hd]
    exact lower_zero _ hx
  have h := F.positive_block he hb hp
  have hl : E * (1-H) = (2:ℂ) • E := by
    rw [Matrix.mul_sub,Matrix.mul_one,he',sub_neg_eq_add,two_smul]
  have hr : (1+H) * B = (2:ℂ) • B := by
    rw [Matrix.add_mul,Matrix.one_mul,hb',two_smul]
  rw [← Matrix.mul_assoc E _ (1+H),← Matrix.mul_assoc E (1-H),Matrix.mul_assoc _ (1+H),
    hl,hr,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul] at h
  exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))).resolve_left
    (by norm_num)

end Frame
end ClassicalFPP.SectionEight.Active
