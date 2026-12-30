import ClassicalFPP.CommutingProductFactors

/-! Multiplication and its differential for algebraic group morphisms. -/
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

/-- The homomorphism of coordinate rings of the multiplication of two
subgroups, together with its expression in product coordinates. -/
structure ProductPull where
  hom : B →ₐc[ℂ] F
  tangent : ∀ D, coordinateTangentMap hom D =
    coordinateTangentMap r (coordinateTangentMap u D) +
    coordinateTangentMap s (coordinateTangentMap v D)
  coordinate : ∀ (e : (C₁ ⊗[ℂ] C₂) ≃ₐ[ℂ] F),
    (∀ x y, e (x ⊗ₜ[ℂ] y) = u x * v y) → ∀ a, hom a = e (subgroupProductCoordinate r s a)
  real_map : ∀ (γ : CoordinateConjugation B) (δ : CoordinateConjugation F),
    (∀ x, u (r (γ.equiv x)) = δ.equiv (u (r x))) →
    (∀ x, v (s (γ.equiv x)) = δ.equiv (v (s x))) →
    ∀ x, hom (γ.equiv x) = δ.equiv (hom x)

def productPull (hp : AlgebraicPointsSeparate F)
    (h : ∀ p q, Commute (pointPullback (F := ℂ) (u.comp r) p)
      (pointPullback (F := ℂ) (v.comp s) q)) : ProductPull r s u v where
  hom := commutingProduct (u.comp r) (v.comp s) hp h
  tangent := composite_tangent r s u v hp h
  coordinate := composite_coordinate r s u v hp h
  real_map := commutingProduct_conjugation _ _ hp h

end ClassicalFPP.CompactFactor
