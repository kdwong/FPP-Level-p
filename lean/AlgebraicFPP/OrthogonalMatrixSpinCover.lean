import AlgebraicFPP.OrthogonalGraphSpin
import AlgebraicFPP.OrthogonalProductLift
import AlgebraicFPP.ProductData

/-! Rational realization of the defining action and spin periods on
one connected compact cover. -/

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

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
local notation "C" => ℂ ⊗[ℝ] A
local notation "E" => ℂ ⊗[ℝ] B
local notation "W" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (C)
local notation "𝔨₂" => AlgebraicGroupLieAlgebra ℂ (E)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (W)
local notation "r₁" => productCoordinateInl A B
local notation "r₂" => productCoordinateInr A B
local notation "π₁" => coordinateTangentMap (A := C) (B := W) (r₁)
local notation "π₂" => coordinateTangentMap (A := E) (B := W) (r₂)
local notation "κ₁" => (CoordinateConjugation.complexification A).tangent
local notation "κ₂" => (CoordinateConjugation.complexification B).tangent
local notation "κ" => (CoordinateConjugation.complexification (A ⊗[ℝ] B)).tangent

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P : CartanPair A g) (M : Matrix J J ℂ)
  (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra M)
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) V) (b : Basis J ℂ V)

local notation "d₀" => corestrictRationalComodule («C» := E) («D» := W) (r₂).toCoalgHom d
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]

open SectionSeven
variable {I : Type} [Fintype I] [DecidableEq I] {D : CompactWeightData P} {e : Basis I ℂ D.h}

theorem orthogonal_spin_cover (R : SpinTorus D e)
    (K : CompactRealization A) (L : CompactRealization B)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hu : Function.Bijective (tangentMatrix d b))
    (hr : ∀ t u, tangentMatrix d b u = (φ (P.inclusion t)).val →
      tangentMatrix d b ((κ₂) u) = (φ (P.inclusion ((κ₁) t))).val)
    (f : (ℂ ⊗[ℝ] B) →ₐc[ℂ] DiagonalLaurentCoordinate I)
    (hh : ∀ j k : I, (halfTurn j).comp f.toAlgHom = (halfTurn k).comp f.toAlgHom)
    (ht : ∀ j, tangentMatrix d b (coordinateTangentMap f (diagonalLaurentTangent j)) =
      (φ ((2 : ℂ) • (e j).val.val)).val) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      Nonempty (SpinTorus (p.weights D) e) ∧
      ∀ X, tangentMatrix d' b X = (φ ((p.upstairs P).inclusion X)).val := by
  letI := product_finite_type A B
  exact orthogonalGraph_spin P (firstPull A B) M φ (d₀) b R K (K.product L) hc
    (product_graph_real P M φ d b hr) (product_graph_projection P M φ d b hu)
    (productCoordinateLift A B (B := DiagonalLaurentCoordinate I) R.restrict f)
    (productCoordinateLift_inl A B (B := DiagonalLaurentCoordinate I) R.restrict f)
    (product_spin_half_turns A B R.restrict f
      (fun j k ↦ (R.full_rotation j).trans (R.full_rotation k).symm) hh)
    (product_spin_graph P M φ d b R f ht)

end ClassicalFPP.CompactFactor
