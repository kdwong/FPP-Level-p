import SharedGK.Modules.Basic
import SharedGK.Modules.Restriction
import SharedGK.CharacterTwists.Characters
import ClassicalFPP.LieRestrictionTensor

/-! Character twists commute with restriction of the Lie action. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000
namespace ClassicalFPP.Representations
open RationalComodule
universe u
variable {B g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates B g} [R : P.Presentation]
    {Q : GKCoordinates B h} [S : Q.Presentation]

theorem compactAction_at_point (X : Representations.{u} P) (k : R.K) (v : X.V) :
    X.compactAction k v = atPoint (R.point k) X.coaction v :=
  (LinearMap.congr_fun (DFunLike.congr_fun (action_coaction X) k) v).symm.trans
    (R.action_apply X.coaction k v)

variable (j : h →ₗ⁅ℂ⁆ g) (hi : j.comp Q.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (χ : PairCharacter P) (ψ : PairCharacter Q)

theorem inflate_at_point (X : Representations.{u} P) (p : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p (inflate j hi ha X).coaction v = atPoint p X.coaction v := by
  exact congrArg (fun c : TauCeti.Comodule ℂ B X.V ↦ atPoint p c v) (inflate_coaction j hi ha X)

private theorem restriction_twist_point (hc : ψ.value.val = χ.value.val)
    (X : Representations.{u} P) (p : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p (pairCharacterTwist ψ (inflate j hi ha X)).coaction v =
      atPoint p (inflate j hi ha (pairCharacterTwist χ X)).coaction v := by
  refine (pairCharacterTwist_atPoint ψ (inflate j hi ha X) p v).trans ?_
  refine Eq.trans ?_ (inflate_at_point j hi ha (pairCharacterTwist χ X) p v).symm
  refine Eq.trans ?_ (pairCharacterTwist_atPoint χ X p v).symm
  exact congrArg₂ (fun c : ℂ ↦ fun z : X.V ↦ c • z) (congrArg p hc) (inflate_at_point j hi ha X p v)

/-- The comparison has identity linear map on each inducing space. -/
def restrictLieTwistIso (hc : ψ.value.val = χ.value.val)
    (hd : ∀ x, ψ.differential x = χ.differential (j x)) :
    restrictLieFunctor j hi ha ⋙ characterTwistFunctor ψ ≅
      characterTwistFunctor χ ⋙ restrictLieFunctor j hi ha := by
  refine NatIso.ofComponents
    (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ?_ ?_) (fun _ ↦ GK.hom_ext rfl)
  · intro k v
    exact (compactAction_at_point (pairCharacterTwist ψ (inflate j hi ha X)) k v).trans
      ((restriction_twist_point j hi ha χ ψ hc X (S.point k) v).trans
        (compactAction_at_point (inflate j hi ha (pairCharacterTwist χ X)) k v).symm)
  · intro x v
    change X.V at v
    refine (pairCharacterTwist_action ψ (inflate j hi ha X) x v).trans ?_
    refine Eq.trans ?_ (pairCharacterTwist_action χ X (j x) v).symm
    exact congrArg (fun c : ℂ ↦ X.action (j x) v + c • v) (hd x)

end ClassicalFPP.Representations
