import AlgebraicFPP.CompactFirstMap
import ClassicalFPP.ProductCoordinateTangentEquiv

/-! The differential of the product of a morphism and the identity. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CompactFactor
open RationalComodule SectionFour
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  (E : Type) [CommRing E] [HopfAlgebra ℝ E]
  (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B))

local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
local notation "K" => ℂ ⊗[ℝ] (B ⊗[ℝ] E)

theorem onFirst_fst (D : AlgebraicGroupLieAlgebra ℂ (K)) :
    (productCoordinateTangentEquiv A E
      (coordinateTangentMap (A := J) (B := K) (onFirst E r) D)).1 =
    coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] B)
      r (productCoordinateTangentEquiv B E D).1 := by
  change ((coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := J) (productCoordinateInl A E)).comp
    (coordinateTangentMap (A := J) (B := K) (onFirst E r))) D =
    ((coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := ℂ ⊗[ℝ] B) r).comp
      (coordinateTangentMap (A := ℂ ⊗[ℝ] B) (B := K) (productCoordinateInl B E))) D
  rw [← coordinateTangentMap_comp,← coordinateTangentMap_comp]
  unfold onFirst
  rw [productCoordinateLift_inl]

theorem onFirst_snd (D : AlgebraicGroupLieAlgebra ℂ (K)) :
    (productCoordinateTangentEquiv A E
      (coordinateTangentMap (A := J) (B := K) (onFirst E r) D)).2 =
    (productCoordinateTangentEquiv B E D).2 := by
  change ((coordinateTangentMap (A := ℂ ⊗[ℝ] E) (B := J) (productCoordinateInr A E)).comp
    (coordinateTangentMap (A := J) (B := K) (onFirst E r))) D =
    coordinateTangentMap (A := ℂ ⊗[ℝ] E) (B := K) (productCoordinateInr B E) D
  rw [← coordinateTangentMap_comp]
  unfold onFirst
  rw [productCoordinateLift_inr]

end CompactFactor

end ClassicalFPP
