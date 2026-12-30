import ClassicalFPP.ProductPull
import ClassicalFPP.ProductCoordinateBialgebra
import ClassicalFPP.TangentSubgroupProductDominance

/-! The multiplication morphism of complementary compact subgroups. -/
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

open Langlands.AlgebraicGeometry

private def productPullOfCommuting {B F C₁ C₂ : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing F] [HopfAlgebra ℂ F] [CommRing C₁] [HopfAlgebra ℂ C₁]
    [CommRing C₂] [HopfAlgebra ℂ C₂]
    (r : B →ₐc[ℂ] C₁) (s : B →ₐc[ℂ] C₂) (u : C₁ →ₐc[ℂ] F) (v : C₂ →ₐc[ℂ] F)
    (hp : AlgebraicPointsSeparate F)
    (hc : ∀ p q, Commute (pointPullback (F := ℂ) r p) (pointPullback (F := ℂ) s q)) :
    ProductPull r s u v :=
  productPull r s u v hp
    (fun p q ↦ hc (pointPullback (F := ℂ) u p) (pointPullback (F := ℂ) v q))

variable {B A₁ A₂ : Type} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  {r : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₁)} {s : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₂)}

local notation "C₁" => (ℂ ⊗[ℝ] A₁)
local notation "C₂" => (ℂ ⊗[ℝ] A₂)
local notation "C₀" => (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
local notation "i₁" => productCoordinateInl A₁ A₂
local notation "i₂" => productCoordinateInr A₁ A₂

/-- Two commuting algebraic subgroups, with the point-separation property
of the algebraic product. -/
structure Multiplication (r : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₁)) (s : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₂)) : Prop where
  points : AlgebraicPointsSeparate (C₀)
  commute : ∀ p q, Commute (pointPullback (F := ℂ) r p) (pointPullback (F := ℂ) s q)

namespace Multiplication
variable (m : Multiplication r s)

/-- Pullback of regular functions along the multiplication map. -/
def product : ProductPull (B := B) (F := (C₀)) («C₁» := (C₁)) («C₂» := (C₂))
    r s (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂) :=
  productPullOfCommuting (B := B) (F := (C₀)) («C₁» := (C₁)) («C₂» := (C₂))
    r s (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂)
    m.points m.commute

abbrev pull : B →ₐc[ℂ] (C₀) := m.product.hom

theorem pull_tangent (D : AlgebraicGroupLieAlgebra ℂ (C₀)) :
    coordinateTangentMap (A := B) (B := (C₀)) m.pull D =
      coordinateTangentMap r (coordinateTangentMap (A := (C₁)) (B := (C₀)) (productCoordinateInl A₁ A₂) D) +
      coordinateTangentMap s (coordinateTangentMap (A := (C₂)) (B := (C₀)) (productCoordinateInr A₁ A₂) D) :=
  m.product.tangent D

theorem pull_eq (a : B) :
    m.pull a = productCoordinateTensorEquiv A₁ A₂ (subgroupProductCoordinate r s a) :=
  m.product.coordinate (productCoordinateTensorEquiv A₁ A₂)
    (productCoordinateTensorEquiv_tmul A₁ A₂) a

/-- Complementarity of the two tangent algebras suffices for dominance.
The intersection of the two groups need not be trivial. -/
theorem pull_injective [Algebra.FiniteType ℂ B]
    (hb : ∀ b : B, b * b = b → b = 0 ∨ b = 1)
    (hr : Function.Surjective r) (hs : Function.Surjective s)
    (hc : IsCompl (coordinateTangentMap r).range.toSubmodule
      (coordinateTangentMap s).range.toSubmodule) : Function.Injective m.pull := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  letI : FiniteDimensional ℂ (hopfAugmentationIdeal ℂ B).Cotangent :=
    finiteDimensional_cotangent_of_noetherian
  intro a b h
  rw [m.pull_eq,m.pull_eq] at h
  exact subgroupProductCoordinate_injective_of_tangent_isCompl hb r s hr hs hc
    ((productCoordinateTensorEquiv A₁ A₂).injective h)

end Multiplication

end ClassicalFPP.CompactFactor
