import ClassicalFPP.SectionFiveQuaternionicZeroStageTransport
import ClassicalFPP.SectionFiveQuaternionicCoordinateTransportLinear

noncomputable section
open CategoryTheory LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The two successive evaluations give the same map when the intermediate
zero-parameter induction is transported to a fixed coarse pair. -/
theorem coarseZeroTransport_composite {A B C H g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [CommRing H] [HopfAlgebra ℂ H]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {R : GKCoordinates H g} [R.Presentation] {p q f : LieSubalgebra ℂ g}
    {P : GKCoordinates A p} [P.Presentation] {Q : GKCoordinates B q} [Q.Presentation] {L : GKCoordinates C f} [L.Presentation]
    {N : OrdinaryInduction.NormalizedData R P} {M : OrdinaryInduction.NormalizedData R Q}
    {F : OrdinaryInduction.NormalizedData R L}
    {D : OrdinaryKnappSteinCoarseStage R p f P L N F}
    {D' : OrdinaryKnappSteinCoarseStage R q f Q L M F}
    {φ : A →ₐc[ℂ] B} {e : p ≃ₗ⁅ℂ⁆ q}
    [(coordinateRestrictedPair P φ).Presentation]
    {hi : e.symm.toLieHom.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion}
    {ha : (e.symm.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P φ).adjoint.coact.comp e.symm.toLinearMap}
    {Z : Representations.{0} L}
    (a : CoarseZeroTransport D D' φ e hi ha Z)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (r : V →ₗ[ℂ] ((D.inner.parameterFunctor D.zeroCharacter D.coarse_bracket).obj Z).V)
    (k : Z.V →ₗ[ℂ] W) (F₀ : V →ₗ[ℂ] W)
    (h : k.comp ((D.inner.parameterEvaluation D.coarse_bracket D.zeroCharacter Z).comp r) = F₀) :
    let X := (D.inner.parameterFunctor D.zeroCharacter D.coarse_bracket).obj Z
    let Y := (D'.inner.parameterFunctor D'.zeroCharacter D'.coarse_bracket).obj Z
    let t := coordinateTransportLinear P Q φ e.symm.toLieHom hi ha X Y a.iso
    k.comp ((D'.inner.parameterEvaluation D'.coarse_bracket D'.zeroCharacter Z).comp (t.comp r)) =
      F₀ := by
  intro X Y t
  refine LinearMap.ext fun z ↦ ?_
  exact (congrArg k (a.evaluation (r z))).trans (LinearMap.congr_fun h z)

end ClassicalFPP.SectionFive
