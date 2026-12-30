import AlgebraicFPP.OrthogonalGraphCover
import AlgebraicFPP.ProductGraphProjection

/-! The tangent graph in the product of an arbitrary compact group
and a compact matrix group. -/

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

local notation "d₀" => corestrictRationalComodule (r₂).toCoalgHom d
local notation "U" => orthogonalGraph P (firstPull A B) M φ (d₀) b
local notation "S" => ((U) : Set (𝔨))
local notation "s₀" => restrict (A := A ⊗[ℝ] B) (S)
local notation "Z" => coordinate (A := A ⊗[ℝ] B) (S)

def tangentMatrix (D : 𝔨₂) : Matrix J J ℂ :=
  letI := d
  LinearMap.toMatrix b b (lieAction V D)

theorem mem_product_graph (D : 𝔨) :
    D ∈ (U) ↔ tangentMatrix d b ((π₂) D) = (φ (P.inclusion ((π₁) D))).val := by
  rw [mem_orthogonalGraph]
  have h := congrArg (LinearMap.toMatrix b b)
    (restricted_differential («C» := E) (D := W) (V := V) (r₂) d D)
  exact iff_of_eq (congrArg (fun z ↦ z = (φ (P.inclusion ((π₁) D))).val) h)

theorem product_graph_real
    (h : ∀ t u, tangentMatrix d b u = (φ (P.inclusion t)).val →
      tangentMatrix d b ((κ₂) u) = (φ (P.inclusion ((κ₁) t))).val) :
    ∀ X ∈ (U), (κ) X ∈ (U) := by
  intro X hX
  rw [mem_product_graph,tangent_inl_real,tangent_inr_real]
  exact h _ _ ((mem_product_graph P M φ d b _).mp hX)

theorem product_graph_projection (h : Function.Bijective (tangentMatrix d b)) (t : 𝔨₁) :
    ∃! X, X ∈ (U) ∧ (π₁) X = t :=
  product_graph_unique A B (fun Y ↦ (φ (P.inclusion Y)).val)
    (tangentMatrix d b) h (S) (mem_product_graph P M φ d b) t

end ClassicalFPP.CompactFactor
