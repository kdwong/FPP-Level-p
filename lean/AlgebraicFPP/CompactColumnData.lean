import SharedGK.Modules.Basic
import ClassicalFPP.DiagonalLaurentTangent
import AlgebraicFPP.OrthogonalProductGraph
import ClassicalFPP.SectionSevenLaurentParity
import AlgebraicFPP.CompactRealization

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionSeven

/-- The compact unitary group in a basis indexed by J. Its differential
is the full matrix algebra. The last condition realizes twice any
integral diagonal family with a common half-turn. -/
structure CompactColumnData (J : Type) [Fintype J] [DecidableEq J] where
  B : Type
  [ring : CommRing B]
  [hopf : HopfAlgebra ℝ B]
  [ft : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  K : CompactRealization B
  V : Type
  [add : AddCommGroup V]
  [scalars : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) V
  b : Basis J ℂ V
  bijective : Function.Bijective (tangentMatrix d b)
  faithful : ∀ p : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ), pointRepresentation d p = 1 → p = 1
  real : ∀ X, tangentMatrix d b ((CoordinateConjugation.complexification B).tangent X) =
    -(tangentMatrix d b X).conjTranspose
  torus : ∀ {I : Type} [Fintype I] [DecidableEq I] (a : I → J → ℤ),
    ∃ f : (ℂ ⊗[ℝ] B) →ₐc[ℂ] DiagonalLaurentCoordinate I,
      (∀ j k : I, (halfTurn j).comp f.toAlgHom = (halfTurn k).comp f.toAlgHom) ∧
      ∀ i, tangentMatrix d b (coordinateTangentMap f (diagonalLaurentTangent i)) =
        (2 : ℂ) • Matrix.diagonal (fun j ↦ (a i j : ℂ))

attribute [instance] CompactColumnData.ring CompactColumnData.hopf CompactColumnData.ft
  CompactColumnData.add CompactColumnData.scalars CompactColumnData.finite

end ClassicalFPP.CompactFactor
