import AlgebraicFPP.GraphSpinTorus
import ClassicalFPP.ProductCoordinateBialgebra

/-! Coordinate projections and the half-turns of the product of two
maps from a single torus. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule
open ABPTV Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable (A B : Type) [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
local notation "C" => ℂ ⊗[ℝ] A
local notation "E" => ℂ ⊗[ℝ] B
local notation "W" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "r₁" => productCoordinateInl A B
local notation "r₂" => productCoordinateInr A B
local notation "π₁" => coordinateTangentMap (A := C) (B := W) (r₁)
local notation "π₂" => coordinateTangentMap (A := E) (B := W) (r₂)

open SectionSeven
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "T" => DiagonalLaurentCoordinate I
variable (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] DiagonalLaurentCoordinate I)
  (g : (ℂ ⊗[ℝ] B) →ₐc[ℂ] DiagonalLaurentCoordinate I)
local notation "s" => productCoordinateLift A B (B := T) f g

theorem product_spin_half_turns
    (hf : ∀ i j : I, (halfTurn i).comp f.toAlgHom = (halfTurn j).comp f.toAlgHom)
    (hg : ∀ i j : I, (halfTurn i).comp g.toAlgHom = (halfTurn j).comp g.toAlgHom)
    (i j : I) :
    (halfTurn i).comp (s).toAlgHom = (halfTurn j).comp (s).toAlgHom := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := (productCoordinateTensorEquiv A B).surjective a
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    have hl : halfTurn i (f x) = halfTurn j (f x) := DFunLike.congr_fun (hf i j) x
    have hr : halfTurn i (g y) = halfTurn j (g y) := DFunLike.congr_fun (hg i j) y
    change halfTurn i ((s) _) = halfTurn j ((s) _)
    rw [productCoordinateLift_tmul,map_mul,map_mul,hl,hr]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem product_spin_tangents {T₁ : Type} [CommRing T₁] [HopfAlgebra ℂ T₁]
    (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] T₁) (v : (ℂ ⊗[ℝ] B) →ₐc[ℂ] T₁)
    (D : AlgebraicGroupLieAlgebra ℂ T₁) :
    let X := coordinateTangentMap (A := W) (B := T₁) (productCoordinateLift A B u v) D
    (π₁) X = coordinateTangentMap u D ∧ (π₂) X = coordinateTangentMap v D := by
  dsimp only
  constructor
  · apply tangentFunctional_injective
    apply LinearMap.ext
    intro x
    rw [coordinateTangentMap_functional, coordinateTangentMap_functional,
      coordinateTangentMap_functional]
    exact congrArg (tangentFunctional T₁ D)
      (DFunLike.congr_fun (productCoordinateLift_inl A B u v) x)
  apply tangentFunctional_injective
  apply LinearMap.ext
  intro x
  rw [coordinateTangentMap_functional, coordinateTangentMap_functional,
    coordinateTangentMap_functional]
  exact congrArg (tangentFunctional T₁ D)
    (DFunLike.congr_fun (productCoordinateLift_inr A B u v) x)

end ClassicalFPP.CompactFactor
