import AlgebraicFPP.CoverLieEquivalence

/-! Interchange of Lie restriction and pullback on connected pairs. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
namespace AlgebraicCover

variable {g' h' : Type} [LieRing g'] [LieAlgebra ℂ g'] [LieRing h'] [LieAlgebra ℂ h']
  {P' : GKCoordinates A g'} [R' : P'.Presentation]
  {Q' : GKCoordinates B h'} [S' : Q'.Presentation]
  (G : AlgebraicCover P Q) (H : AlgebraicCover P' Q')
  (i : g' →ₗ⁅ℂ⁆ g) (hi : i.comp P'.inclusion = P.inclusion)
  (ai : (i.toLinearMap.rTensor A).comp P'.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)
  (j : h' →ₗ⁅ℂ⁆ h) (hj : j.comp Q'.inclusion = Q.inclusion)
  (aj : (j.toLinearMap.rTensor B).comp Q'.adjoint.coact = Q.adjoint.coact.comp j.toLinearMap)

/-- For connected compact groups it suffices to compare the two
restricted Lie actions, even for non-reductive Lie subalgebras. -/
def lieRestrictionSquare (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (hl : ∀ x, G.lie (j x) = i (H.lie x)) :
    G.pullFunctor ⋙ restrictLieFunctor j hj aj ≅
      restrictLieFunctor i hi ai ⋙ H.pullFunctor := by
  refine NatIso.ofComponents (fun X ↦ isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    (Representations.intertwines_of_lie hc (inflate j hj aj (G.pull X))
      (H.pull (inflate i hi ai X)) (LinearMap.id : Module.End ℂ X.V)
      (fun x v ↦ congrArg (fun u ↦ X.action u v) (hl x)))) ?_
  intros
  exact Representations.hom_ext rfl

end AlgebraicCover

end ClassicalFPP
