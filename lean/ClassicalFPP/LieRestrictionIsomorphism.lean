import SharedGK.Modules.Basic
import ClassicalFPP.LieRestrictionCharacter

/-! An isomorphism after restricting the Lie algebra and keeping the compact group. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000
namespace ClassicalFPP.Representations
open RationalComodule
universe u
variable {B g h : Type u} [CommRing B] [Bialgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates B g} [R : P.Presentation]
    {Q : GKCoordinates B h} [S : Q.Presentation]

variable (j : h →ₗ⁅ℂ⁆ g) (hi : j.comp Q.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)

/-- For a change of Lie algebra with fixed compact group, the compact
intertwining condition can be verified before restriction. -/
def restrictLieIsoOfPoints (X : Representations.{u} P) (Y : Representations.{u} Q)
    (e : X.V ≃ₗ[ℂ] Y.V)
    (hk : ∀ (p : B →ₐ[ℂ] ℂ) v, e (atPoint p X.coaction v) = atPoint p Y.coaction (e v))
    (hl : ∀ x v, e (X.action (j x) v) = Y.action x (e v)) :
    (restrictLieFunctor j hi ha).obj X ≅ Y := by
  refine GK.isoOfLinearEquiv e ?_ hl
  intro k v
  change X.V at v
  have hp (U : Representations.{u} Q) (w : U.V) :
      U.compactAction k w = atPoint (S.point k) U.coaction w :=
    (LinearMap.congr_fun (DFunLike.congr_fun (action_coaction U) k) w).symm.trans
      (S.action_apply U.coaction k w)
  have hu : atPoint (S.point k) (inflate j hi ha X).coaction v = atPoint (S.point k) X.coaction v :=
    congrArg (fun c : TauCeti.Comodule ℂ B X.V ↦ atPoint (S.point k) c v)
      (inflate_coaction j hi ha X)
  exact (congrArg e ((hp (inflate j hi ha X) v).trans hu)).trans
    ((hk (S.point k) v).trans (hp Y (e v)).symm)

end ClassicalFPP.Representations
