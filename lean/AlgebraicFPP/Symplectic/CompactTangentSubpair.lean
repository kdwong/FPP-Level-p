import SharedGK.Modules.Subpairs
import SharedGK.Modules.Structure
import ClassicalFPP.RationalPointSeparation

/-! The compact subpair of an arbitrary algebraic Harish–Chandra pair. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace ClassicalFPP.GKCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates A g) [R : P.Presentation]

include R in
/-- The image of the infinitesimal compact action is invariant even
when the ambient Lie algebra has nonzero centre. -/
theorem tangent_range_stable (p : A →ₐ[ℂ] ℂ) (x : g) (hx : x ∈ P.inclusion.range) :
    atPoint p P.adjoint x ∈ P.inclusion.range := by
  obtain ⟨Y, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := R.point_surjective p
  obtain ⟨D, rfl⟩ := R.onto Y
  obtain ⟨Z, _, hZ⟩ := R.pair.equivariant k D
  refine ⟨R.tangent Z, ?_⟩
  exact (R.embedding Z).trans (hZ.trans
    ((congrArg (R.pair.adjoint k) (R.embedding D).symm).trans
      (LinearMap.congr_fun (R.adjoint k) _).symm))

private def tangentSubcomodule :
    letI := P.adjoint
    TauCeti.Subcomodule ℂ A g :=
  subcomoduleOfAlgebraicPoints R.separates P.adjoint P.inclusion.range.toSubmodule
    P.tangent_range_stable

/-- The algebraic compact pair with Lie algebra equal to the image
of the tangent space of the group. -/
def tangentPair : GKCoordinates A P.inclusion.range where
  inclusion := P.inclusion.rangeRestrict
  adjoint :=
    letI := P.adjoint
    TauCeti.Subcomodule.instComodule P.tangentSubcomodule

theorem tangentPair_inclusion :
    P.inclusion.range.incl.comp P.tangentPair.inclusion = P.inclusion :=
  LieHom.ext fun _ ↦ rfl

theorem tangentPair_full : Function.Surjective P.tangentPair.inclusion :=
  P.inclusion.surjective_rangeRestrict

theorem tangentPair_adjoint :
    (P.inclusion.range.incl.toLinearMap.rTensor A).comp P.tangentPair.adjoint.coact =
      P.adjoint.coact.comp P.inclusion.range.incl.toLinearMap :=
  letI := P.adjoint
  (TauCeti.Subcomodule.subtype P.tangentSubcomodule).map_coact

instance tangentPairPresentation : P.tangentPair.Presentation :=
  R.subalgebra P.tangentPair P.tangentPair_inclusion P.tangentPair_adjoint

end ClassicalFPP.GKCoordinates
