import ClassicalFPP.CommutingProductTangent
import ClassicalFPP.TangentSubgroupProductDominance

/-! The differential and coordinate map of multiplication after composition. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {B F C₁ C₂ : Type} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing F] [HopfAlgebra ℂ F] [CommRing C₁] [HopfAlgebra ℂ C₁]
  [CommRing C₂] [HopfAlgebra ℂ C₂]
  (r : B →ₐc[ℂ] C₁) (s : B →ₐc[ℂ] C₂) (u : C₁ →ₐc[ℂ] F) (v : C₂ →ₐc[ℂ] F)
  (hp : AlgebraicPointsSeparate F)
  (h : ∀ p q, Commute (pointPullback (F := ℂ) (u.comp r) p)
    (pointPullback (F := ℂ) (v.comp s) q))

theorem composite_tangent (D : AlgebraicGroupLieAlgebra ℂ F) :
    coordinateTangentMap (commutingProduct (u.comp r) (v.comp s) hp h) D =
      coordinateTangentMap r (coordinateTangentMap u D) +
      coordinateTangentMap s (coordinateTangentMap v D) := by
  rw [tangent_commutingProduct,coordinateTangentMap_comp,coordinateTangentMap_comp]
  rfl

theorem composite_coordinate (e : (C₁ ⊗[ℂ] C₂) ≃ₐ[ℂ] F)
    (he : ∀ x y, e (x ⊗ₜ[ℂ] y) = u x * v y) (a : B) :
    commutingProduct (u.comp r) (v.comp s) hp h a =
      e (subgroupProductCoordinate r s a) := by
  rw [commutingProduct_apply]
  change _ = e (Algebra.TensorProduct.map r.toAlgHom s.toAlgHom (Coalgebra.comul a))
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.map_tmul,he]
    rfl

end ClassicalFPP.CompactFactor
