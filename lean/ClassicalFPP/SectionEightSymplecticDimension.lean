import ClassicalFPP.SectionEightSymplecticCoordinates
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The dimension of the primitive part of the alternating square. -/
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
open SphericalMoments

def coordinatesEquiv : traceless ≃ₗ[ℂ] ℂ × Plane where
  toFun X := (height X.val,X.val.toBlocks₁₂)
  invFun y := ⟨coordinates y.1 y.2,coordinates_mem y.1 y.2⟩
  left_inv X := Subtype.ext (coordinates_of_mem X.property)
  right_inv y := Prod.ext (coordinates_height y.1 y.2) rfl
  map_add' X Y := by
    apply Prod.ext
    · change (X.val.toBlocks₁₁ + Y.val.toBlocks₁₁).trace / _ = height X.val + height Y.val
      rw [trace_add,add_div]
      rfl
    rfl
  map_smul' t X := by
    apply Prod.ext
    · change (t • X.val.toBlocks₁₁).trace / _ = t • height X.val
      rw [trace_smul,smul_eq_mul,smul_eq_mul,mul_div_assoc]
      rfl
    rfl

theorem primitive_dimension : Module.finrank ℂ primitive = 5 := by
  rw [primitiveEquiv.finrank_eq,coordinatesEquiv.finrank_eq,Module.finrank_prod]
  norm_num [Plane,Module.finrank_matrix]

end ClassicalFPP.SectionEight.Active
