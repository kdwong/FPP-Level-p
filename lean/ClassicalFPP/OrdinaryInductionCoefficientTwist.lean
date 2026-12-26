import ClassicalFPP.ExternalOrdinaryInduction
import ClassicalFPP.PairCharacterPullbackSum

/-! Moving a Levi character into the actual normalized inducing coefficient. -/

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : PairCoordinates A g} {L : PairCoordinates B l}

/-- Pulling a character back from the actual Levi and inserting it as
the induction parameter gives the same normalized induced joint module
as twisting the original Levi coefficient by that character. -/
def parameterInductionTwistIso (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter L) (Z : GKModule.{u} L) :
    ((N.parameterFunctor (χ.pullbackAlong N.parabolicData.projection
      N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint) hP).obj Z) ≅
        (N.functor hP).obj (pairCharacterTwist χ Z) := by
  let ψ := χ.pullbackAlong N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint
  let R := GKModule.restrictLieFunctor N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint
  let U := pairCharacterTwist ψ ((N.inflationFunctor).obj Z)
  let V := (N.inflationFunctor).obj (pairCharacterTwist χ Z)
  let E : U ≅ V := by
    refine GKModule.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ⟨?_, ?_⟩
    · intro x v
      change Z.V at v
      have hU : (U.action x : Module.End ℂ Z.V) v =
          (Z.action (N.parabolicData.projection x) v + N.halfDensity.differential x • v) +
            χ.differential (N.parabolicData.projection x) • v :=
        (pairCharacterTwist_action ψ (pairCharacterTwist N.halfDensity (R.obj Z)) x v).trans
          (congrArg (fun w : Z.V ↦ w + χ.differential (N.parabolicData.projection x) • v)
            (pairCharacterTwist_action N.halfDensity (R.obj Z) x v))
      have hV : (V.action x : Module.End ℂ Z.V) v =
          (Z.action (N.parabolicData.projection x) v + χ.differential (N.parabolicData.projection x) • v) +
            N.halfDensity.differential x • v :=
        (pairCharacterTwist_action N.halfDensity (R.obj (pairCharacterTwist χ Z)) x v).trans
          (congrArg (fun w : Z.V ↦ w + N.halfDensity.differential x • v)
            (pairCharacterTwist_action χ Z (N.parabolicData.projection x) v))
      exact hU.trans ((add_right_comm _ _ _).trans hV.symm)
    · change V.coact.comp LinearMap.id = (LinearMap.id.rTensor B).comp U.coact
      rw [LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]
      apply LinearMap.ext
      intro v
      change shift Z.V (N.halfDensity.value : B) (shift Z.V (χ.value : B) (Z.coact v)) =
        shift Z.V (χ.value : B) (shift Z.V (N.halfDensity.value : B) (Z.coact v))
      generalize Z.coact v = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul w b =>
        change w ⊗ₜ[ℂ] ((b * (χ.value : B)) * (N.halfDensity.value : B)) =
          w ⊗ₜ[ℂ] ((b * (N.halfDensity.value : B)) * (χ.value : B))
        congr 1
        ac_rfl
  let F := RationalCoinduction.lieCoinductionFunctor
    N.parabolicData.parabolic N.parabolicData.ambientPair N.parabolicData.parabolicPair
    N.parabolicData.ambient_bracket N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion ⋙ GKModule.zuckermanFunctor hP
      N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
  change F.obj U ≅ F.obj V
  exact F.mapIso E

end ClassicalFPP.OrdinaryInduction.NormalizedData
