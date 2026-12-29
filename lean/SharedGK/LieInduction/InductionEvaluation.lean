import SharedGK.Modules.Basic
import SharedGK.LieInduction.LieExact
import SharedGK.Modules.Subpairs
import SharedGK.Comparison.CanonicalLie
import ClassicalFPP.LieRestrictionInduction

/-! Comparison on the balanced enveloping tensor product. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

open RationalInduction RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B g : Type} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {H : LieSubalgebra ℂ g} {P : GKCoordinates B g} {Q : GKCoordinates B H}
  (E : P.Presentation)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (Z : GK.{0} (E.stable Q hinc hi).pair)

local notation "q" => E.stable Q hinc hi
local notation "Y" => RationalInduction.pairModule H P Q Z hP hi hinc hder

set_option maxHeartbeats 350000 in
/-- The canonical isomorphism on the balanced tensor product is the identity
on vectors. It suffices to compare the two actions on the inducing vectors. -/
def inductionEvaluation :
    letI := E
    letI := E.subalgebra Q hinc hi
    (q).inducedSpace Z ≅ Y := by
  letI := E
  letI := E.subalgebra Q hinc hi
  let u : Z ⟶ (q).restrict.obj Y :=
    lieInducedHomEquiv H P Q hP hi hinc hder Z Y (𝟙 Y) ≫
      (lieRestrictionIso (G := P) Q hinc hi).hom.app Y
  let e := (q).inductionHom Z Y
  let f := e.symm u
  have he : GK.linear f = (LinearMap.id : Module.End ℂ (compactLieInducedModule H Z.lieAction)) := by
    apply induced_eq_id Z.lieAction
    · exact fun x y ↦ GK.lie f x y
    · intro v
      exact congrArg (fun g : Z ⟶ (q).restrict.obj Y ↦ GK.linear g v) (e.apply_symm_apply u)
  refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ (compactLieInducedModule H Z.lieAction))
    ?_ (fun _ _ ↦ rfl)
  intro k v
  have hk := GK.group f k v
  rw [he] at hk
  exact hk

theorem inductionEvaluation_apply (v : (compactLieInducedModule H Z.lieAction)) :
    GK.linear (inductionEvaluation E hP hi hinc hder Z).hom v = v := rfl

end ClassicalFPP.ABPTV
