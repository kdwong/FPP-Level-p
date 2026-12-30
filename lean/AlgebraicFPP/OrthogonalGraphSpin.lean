import AlgebraicFPP.OrthogonalGraphExtension
import AlgebraicFPP.GeneratedSpinCover

/-! Simultaneous realization of the differential and the periods of
a spin torus on the connected cover of a tangent graph. -/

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


variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] W)]

theorem orthogonalGraph_compact
    (K : CompactRealization A) (L : CompactRealization W)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hr : ∀ X ∈ (U), (CoordinateConjugation.complexification W).tangent X ∈ (U))
    (hu : ∀ t, ∃! D, D ∈ (U) ∧ coordinateTangentMap (π₀) D = t) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      ∀ X, tangentMatrix d' b X = (φ ((p.upstairs P).inclusion X)).val := by
  obtain ⟨A',r,H,t,L',p,d',hd,_,hx⟩ :=
    orthogonalGraph_extension P i M φ d b K L hc hr hu (fun A' [CommRing A'] [HopfAlgebra ℝ A'] (_ : Inflation A A') ↦ True)
      (fun _ _ ↦ trivial)
  exact ⟨A',r,H,t,L',p,d',hd,hx⟩

open SectionSeven
variable {I : Type} [Fintype I] [DecidableEq I] {D : CompactWeightData P} {e : Basis I ℂ D.h}

theorem orthogonalGraph_spin (R : SpinTorus D e)
    (K : CompactRealization A) (L : CompactRealization W)
    (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hr : ∀ X ∈ (U), (CoordinateConjugation.complexification W).tangent X ∈ (U))
    (hu : ∀ t, ∃! D, D ∈ (U) ∧ coordinateTangentMap (π₀) D = t)
    (s : (ℂ ⊗[ℝ] W) →ₐc[ℂ] DiagonalLaurentCoordinate I)
    (hs : s.comp (π₀) = R.restrict)
    (hh : ∀ j k : I, (halfTurn j).comp s.toAlgHom = (halfTurn k).comp s.toAlgHom)
    (ht : ∀ j, coordinateTangentMap s (diagonalLaurentTangent j) ∈ (U)) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      Nonempty (SpinTorus (p.weights D) e) ∧
      ∀ X, tangentMatrix d' b X = (φ ((p.upstairs P).inclusion X)).val :=
  orthogonalGraph_extension P i M φ d b K L hc hr hu
    (fun A' [CommRing A'] [HopfAlgebra ℝ A'] (p : Inflation A A') ↦ Nonempty (SpinTorus (p.weights D) e))
    (fun p hp ↦ generated_spin_cover R i (U) p hp hr s hs hh ht)

end ClassicalFPP.CompactFactor
