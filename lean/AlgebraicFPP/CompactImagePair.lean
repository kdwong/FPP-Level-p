import AlgebraicFPP.PairEquations
import ClassicalFPP.RationalCompactGKModule
import SharedGK.Modules.Subpairs
import SharedGK.Modules.Structure

/-! The compact Lie subalgebra of an arbitrary algebraic pair.
The ambient Lie algebra may have a nontrivial centre. -/

noncomputable section

open scoped Classical TensorProduct
open Langlands.RealCoveringGroups LieAlgebra WithConv ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.GKCoordinates.Presentation

universe u v

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} (R : P.Presentation)

private def imageAdjoint :
    letI := P.adjoint
    TauCeti.Subcomodule ℂ A g :=
  subcomoduleOfAlgebraicPoints R.separates P.adjoint P.inclusion.range.toSubmodule (by
    intro p x hx
    obtain ⟨Y,rfl⟩ := hx
    exact ⟨conjugateTangent (toConv p) Y, (R.equivariance (toConv p) Y).symm⟩)

/-- Restriction of the algebraic pair to the image of the compact Lie algebra. -/
def compactImage : GKCoordinates A P.inclusion.range where
  inclusion := P.inclusion.rangeRestrict
  adjoint := letI := P.adjoint
             R.imageAdjoint.instComodule

theorem image_inclusion :
    P.inclusion.range.incl.comp R.compactImage.inclusion = P.inclusion := rfl

theorem image_adjoint :
    (P.inclusion.range.incl.toLinearMap.rTensor A).comp R.compactImage.adjoint.coact =
      P.adjoint.coact.comp P.inclusion.range.incl.toLinearMap :=
  letI := P.adjoint
  R.imageAdjoint.subtype.map_coact

instance compactImagePresentation : R.compactImage.Presentation :=
  R.subalgebra (U := P.inclusion.range) R.compactImage R.image_inclusion R.image_adjoint

/-- Every rational compact action determines a representation of this pair
by differentiation. -/
def compactImageModule {V : Type v} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) : Representations.{v} R.compactImage := by
  let e := LieEquiv.ofInjective P.inclusion R.injective
  refine ofTangentEquiv R.compactImage R.separates e.symm ?_ ?_ c
  · exact fun D ↦ e.symm_apply_apply D
  · intro p Y
    obtain ⟨D,rfl⟩ := P.inclusion.surjective_rangeRestrict Y
    have h := R.compactImagePresentation.equivariance p D
    change e.symm (atPoint p.ofConv R.compactImage.adjoint (R.compactImage.inclusion D)) =
      conjugateTangent p (e.symm (e D))
    rw [h,e.symm_apply_apply]
    exact e.symm_apply_apply _

@[simp] theorem compactImageModule_coaction {V : Type v} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) : (R.compactImageModule c).coaction = c :=
  R.compactImagePresentation.action_injective
    (Representations.action_coaction (R.compactImageModule c))

end ClassicalFPP.GKCoordinates.Presentation
