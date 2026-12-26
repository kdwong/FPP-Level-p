import SharedGK.LieExact
import SharedGK.Subpairs
import SharedGK.Evaluation
import ClassicalFPP.LieRestrictionInduction

/-! Comparison on the balanced enveloping tensor product. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

open RationalInduction RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B g : Type} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {H : LieSubalgebra ℂ g} {P : PairCoordinates B g} {Q : PairCoordinates B H}
  (E : P.toGKCoordinates.Presentation)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (Z : GKModule.{0} Q)

local notation "q" => E.stable Q.toGKCoordinates hinc hi
local notation "T" => E.subalgebra Q.toGKCoordinates hinc hi
local notation "W" => GKModule.realize T Z
local notation "Y" => RationalInduction.pairModule H P Q Z hP hi hinc hder
local notation "X" => GKModule.realize E Y

set_option maxHeartbeats 250000 in
/-- On a presented pair the compact actions on the two balanced tensor
products coincide. The proof uses only the universal property on generators. -/
def inductionEvaluation : (q).inducedSpace W ≅ X := by
  let u : W ⟶ (q).restrict.obj X :=
    (GKModule.evaluation T).map (lieInducedHomEquiv H P Q hP hi hinc hder Z Y (𝟙 Y))
  let e := (q).inductionHom W X
  let f := e.symm u
  have he : GK.linear f = (LinearMap.id : Module.End ℂ (compactLieInducedModule H Z.action)) := by
    apply induced_eq_id Z.action
    · exact fun x y ↦ GK.lie f x y
    · intro v
      exact congrArg (fun g : W ⟶ (q).restrict.obj X ↦ GK.linear g v) (e.apply_symm_apply u)
  refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ (compactLieInducedModule H Z.action))
    ?_ (fun _ _ ↦ rfl)
  intro k v
  have hk := GK.group f k v
  rw [he] at hk
  exact hk

theorem inductionEvaluation_apply (v : (compactLieInducedModule H Z.action)) :
    GK.linear (inductionEvaluation E hP hi hinc hder Z).hom v = v := rfl

end ClassicalFPP.ABPTV
