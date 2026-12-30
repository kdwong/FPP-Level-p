import AlgebraicFPP.OrthogonalProductGraph
import AlgebraicFPP.GeneratedConnected
import AlgebraicFPP.GeneratedCompact
import AlgebraicFPP.ProductCompact

/-! The compact cover associated to a tangent graph. The last
hypothesis records any additional property obtained by factorization
through the generated subgroup. -/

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


private theorem graph_extension_package {T : Type} [CommRing T] [HopfAlgebra ℝ T]
    (F : ∀ (A' : Type) [CommRing A'] [HopfAlgebra ℝ A'], Inflation A A' → Prop)
    (t : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] T)) (K : CompactRealization T)
    (hc : ∀ x : ℂ ⊗[ℝ] T, x*x = x → x = 0 ∨ x = 1)
    (a : (B) →ₐc[ℂ] (ℂ ⊗[ℝ] T))
    (hf : ∀ p : Inflation A T, p.pullℂ = a.comp (π₀) → F T p)
    (h : ∃ p : Inflation A T, p.pullℂ = a.comp (π₀) ∧
      letI := corestrictRationalComodule a.toCoalgHom d
      ∀ E, LinearMap.toMatrix b b (lieAction V E) = (φ ((p.upstairs P).inclusion E)).val) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      F A' p ∧
      ∀ X, tangentMatrix d' b X = (φ ((p.upstairs P).inclusion X)).val := by
  obtain ⟨p,hp,hact⟩ := h
  exact ⟨T,_,_,t,K,p,corestrictRationalComodule a.toCoalgHom d,hc,hf p hp,hact⟩

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] W)]

theorem orthogonalGraph_extension
    (K : CompactRealization A) (L : CompactRealization W)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hr : ∀ X ∈ (U), (CoordinateConjugation.complexification W).tangent X ∈ (U))
    (hu : ∀ t, ∃! D, D ∈ (U) ∧ coordinateTangentMap (π₀) D = t)
    (F : ∀ (A' : Type) [CommRing A'] [HopfAlgebra ℝ A'], Inflation A A' → Prop)
    (hF : ∀ p : Inflation A (Z), p.pullℂ = (s₀).comp (π₀) → F (Z) p) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      F A' p ∧
      ∀ X, tangentMatrix d' b X = (φ ((p.upstairs P).inclusion X)).val :=
  graph_extension_package P i M φ d b (T := Z) F (finite_type (A := W) (S)) (compact L (S))
    (generated_connected (A := W) (S)) (s₀) hF (orthogonalGraph_cover P i M φ d b K L hc hr hu)

end ClassicalFPP.CompactFactor
