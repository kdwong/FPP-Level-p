import AlgebraicFPP.OrthogonalProductGraph
import AlgebraicFPP.ProductSpinLift
import AlgebraicFPP.GeneratedSpinCover
import AlgebraicFPP.ProductCompact

/-! Simultaneous lifting of a compact differential and its spin torus. -/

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
local notation "U" => orthogonalGraph P (firstPull A B) M φ (d₀) b
local notation "S" => ((U) : Set (𝔨))
local notation "s₀" => restrict (A := A ⊗[ℝ] B) (S)
local notation "Z" => coordinate (A := A ⊗[ℝ] B) (S)

open SectionSeven

variable {I : Type} [Fintype I] [DecidableEq I] {D : CompactWeightData P} {e : Basis I ℂ D.h}
  (R : SpinTorus D e)
  (f : (ℂ ⊗[ℝ] B) →ₐc[ℂ] DiagonalLaurentCoordinate I)
local notation "T" => DiagonalLaurentCoordinate I
local notation "s" => productCoordinateLift A B (B := T) R.restrict f

theorem product_spin_graph
    (ht : ∀ j, tangentMatrix d b (coordinateTangentMap f (diagonalLaurentTangent j)) =
      (φ ((2 : ℂ) • (e j).val.val)).val) (j : I) :
    coordinateTangentMap (A := W) (B := T) (s) (diagonalLaurentTangent j) ∈ (U) := by
  obtain ⟨ha,hb⟩ := product_spin_tangents A B R.restrict f (diagonalLaurentTangent j)
  rw [mem_product_graph,ha,hb,R.tangent,map_smul,P.compactTangentEquiv_inclusion]
  exact ht j

end ClassicalFPP.CompactFactor
