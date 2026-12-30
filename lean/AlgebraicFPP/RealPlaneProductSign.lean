import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneDeterminants

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SectionFour.RealPlane
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns

open Matrix
local notation "Z₂" => planeOrthogonalGenericMatrix

theorem determinant_square : (Z₂).det * (Z₂).det = 1 := by
  have hm := planeOrthogonalGenericMatrix_det_power 1 (by decide) 0 0
  have hn := planeOrthogonalGenericMatrix_det_power 1 (by decide) 0 1
  simp only [pow_one, if_true] at hm
  simp only [pow_one, zero_ne_one, if_false] at hn
  nth_rw 2 [Matrix.det_fin_two]
  rw [mul_sub,← mul_assoc,← mul_assoc,hm,hn,neg_mul,sub_neg_eq_add]
  exact planeOrthogonalGenericMatrix_opposite_sum

variable {n : ℕ}

/-- The determinant constraint on the block orthogonal subgroup. -/
def determinants (r : Fin n → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (hr : ∏ i, r i (Z₂).det = 1) : Signs n :=
  ⟨fun i ↦ r i (Z₂).det, fun i ↦ by rw [← map_mul,determinant_square,map_one],hr⟩

def changeOrientation (d : Signs n) (s : PlaneSigns n) : PlaneSigns n :=
  ⟨fun i ↦ d.val i * s.val i, fun i ↦ by
    rw [mul_mul_mul_comm,d.property.1 i,s.property i,mul_one]⟩

theorem same_sign {s t : Bool} (h : sign s = sign t) : s = t := by
  cases s <;> cases t <;> norm_num [sign] at *

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
