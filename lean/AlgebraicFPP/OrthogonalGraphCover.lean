import AlgebraicFPP.TangentRestrictionFormula
import AlgebraicFPP.OrthogonalGraph

/-! A compact cover carrying the defining representation of the
orthogonal Lie algebra. -/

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
open ABPTV Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A W g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing W] [HopfAlgebra ℝ W]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P : CartanPair A g) (i : A →ₐc[ℝ] W) (M : Matrix J J ℂ)
  (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra M)
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] W) V) (b : Basis J ℂ V)

local notation "C" => ℂ ⊗[ℝ] A
local notation "B" => ℂ ⊗[ℝ] W
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (B)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "π₀" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) i
local notation "a₀" => P.inclusion.comp (coordinateTangentMap (π₀))

local notation "U" => orthogonalGraph P i M φ d b
local notation "S" => ((U) : Set (𝔨))
local notation "s₀" => restrict (A := W) (S)
local notation "Z" => coordinate (A := W) (S)

private theorem tangent_cover_matrix {T₀ : Type} [CommRing T₀] [HopfAlgebra ℝ T₀]
    (r : (ℂ ⊗[ℝ] W) →ₐc[ℂ] (ℂ ⊗[ℝ] T₀))
    (p : Inflation A T₀)
    (he : ∀ E, p.tangent E = coordinateTangentMap (π₀) (coordinateTangentMap r E))
    (hu : ∀ E, coordinateTangentMap r E ∈ (U)) :
    letI := corestrictRationalComodule r.toCoalgHom d
    ∀ E, LinearMap.toMatrix b b (lieAction V E) = (φ ((p.upstairs P).inclusion E)).val := by
  letI := corestrictRationalComodule r.toCoalgHom d
  change ∀ E, LinearMap.toMatrix b b (lieAction V E) = (φ (P.inclusion (p.tangent E))).val
  intro E
  have h := (mem_orthogonalGraph P i M φ d b _).mp (hu E)
  have hm := congrArg (LinearMap.toMatrix b b) (restricted_differential r d E)
  rw [he]
  exact hm.trans h

/-- The graph and the ambient algebraic group are independent of the
choice of coordinate algebra used for its connected subgroup. -/
private theorem graph_matrix_exists {T₀ : Type} [CommRing T₀] [HopfAlgebra ℝ T₀]
    (r : (ℂ ⊗[ℝ] W) →ₐc[ℂ] (ℂ ⊗[ℝ] T₀))
    (ht : ∀ E, coordinateTangentMap r E ∈ (U))
    (h : ∃ p : Inflation A T₀, p.pullℂ = r.comp (π₀) ∧
      ∀ E, p.tangent E = coordinateTangentMap (π₀) (coordinateTangentMap r E)) :
    ∃ p : Inflation A T₀, p.pullℂ = r.comp (π₀) ∧
      letI := corestrictRationalComodule r.toCoalgHom d
      ∀ E, LinearMap.toMatrix b b (lieAction V E) = (φ ((p.upstairs P).inclusion E)).val := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,tangent_cover_matrix P i M φ d b r p he ht⟩

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem orthogonalGraph_cover
    (K : CompactRealization A) (L : CompactRealization W)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hr : ∀ X ∈ (U), (CoordinateConjugation.complexification W).tangent X ∈ (U))
    (hu : ∀ t, ∃! D, D ∈ (U) ∧ coordinateTangentMap (π₀) D = t) :
    ∃ p : Inflation A (Z), p.pullℂ = (s₀).comp (π₀) ∧
      letI := corestrictRationalComodule (s₀).toCoalgHom d
      ∀ E, LinearMap.toMatrix b b (lieAction V E) = (φ ((p.upstairs P).inclusion E)).val := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (C)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have ht := tangent_mem_orthogonalGraph P i M φ d b L.algebraicPoints
  exact graph_matrix_exists P i M φ d b (T₀ := Z) (s₀) ht
    (graph_cover i (U) K.algebraicPoints hc hr ht hu)

end ClassicalFPP.CompactFactor
