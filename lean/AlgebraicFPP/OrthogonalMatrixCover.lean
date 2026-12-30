import AlgebraicFPP.OrthogonalGraphSpin
import AlgebraicFPP.OrthogonalProductGraph
import AlgebraicFPP.ProductData
import AlgebraicFPP.ProductCompact

/-! The compact cover on which the full defining orthogonal space is
a rational representation. -/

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

local notation "d₀" => corestrictRationalComodule («C» := E) (D := W) (r₂).toCoalgHom d
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]

/-- The second compact factor supplies the missing defining action.
Only its differential is prescribed on the graph. -/
theorem orthogonal_product_cover
    (K : CompactRealization A) (L : CompactRealization B)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hu : Function.Bijective (tangentMatrix d b))
    (hr : ∀ t u, tangentMatrix d b u = (φ (P.inclusion t)).val →
      tangentMatrix d b ((κ₂) u) = (φ (P.inclusion ((κ₁) t))).val) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      ∀ X, tangentMatrix d' b X = (φ ((p.upstairs P).inclusion X)).val := by
  letI := product_finite_type A B
  exact orthogonalGraph_compact P (firstPull A B) M φ (d₀) b K (K.product L) hc
    (product_graph_real P M φ d b hr) (product_graph_projection P M φ d b hu)

end ClassicalFPP.CompactFactor
