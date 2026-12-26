import SharedGK.AdjunctionCounit
import SharedGK.Evaluation
import SharedGK.CompactRestriction
import ClassicalFPP.ZuckermanDerived

/-! Interpretation of the compact adjunction on algebraic points. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

open GKModule
variable {A B g : Type} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {Q : PairCoordinates B g}
  (E : P.toGKCoordinates.Presentation) (F : Q.toGKCoordinates.Presentation)
  (u : PairCoordinates.CompactRestriction P Q) (r : F.pair.CompactMap E.pair)
  (hu : ∀ k, E.point (r.hom k) = (F.point k).comp u.coordinate.toAlgHom)

local notation "T" => GKModule.presentation (P := P) E
local notation "S" => GKModule.presentation (P := Q) F

/-- Restricting a compact coaction amounts to evaluating its coefficients on
the smaller group. Both sides have the original Lie action. -/
def coefficientRestriction :
    (T).inverse ⋙ restrictCompactFunctor u ≅ r.restrict ⋙ (S).inverse :=
  NatIso.ofComponents (fun X ↦
    GKModule.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
      ((GKModule.intertwines_iff F _ _ _).mpr (by
        refine ⟨fun k v ↦ ?_, fun _ _ ↦ rfl⟩
        let Z := GKModule.coordinates (P := P) E X
        let Y := GKModule.restrictCompact u Z
        refine (F.action_apply Y.coaction k v).trans ?_
        refine Eq.trans ?_ (LinearMap.congr_fun (DFunLike.congr_fun
          (GKModule.coordinates_action (P := Q) F (r.restrict.obj X)) k) v).symm
        refine Eq.trans ?_ (LinearMap.congr_fun (DFunLike.congr_fun
          (GKModule.coordinates_action (P := P) E X) (r.hom k)) v)
        refine Eq.trans ?_ (E.action_apply Z.coaction (r.hom k) v).symm
        rw [hu]
        change LinearMap.tensorComponent (F.point k).toLinearMap
            (u.coordinate.toCoalgHom.toLinearMap.lTensor _ (Z.coact v)) =
          LinearMap.tensorComponent ((F.point k).comp u.coordinate.toAlgHom).toLinearMap (Z.coact v)
        rw [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
        rfl)))
    (fun _ ↦ hom_ext rfl)

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
local notation "Γ" => zuckermanFunctor (Q := Q) hP u.coordinate.toCoalgHom.toLinearMap
local notation "α" => restrictCompactZuckermanAdjunction u hP

/-- Evaluation of the coefficient calculation for the Zuckerman functor. -/
def coefficientZuckerman :
    Γ ⋙ (T).functor ≅ (S).functor ⋙ r.zuckerman :=
  Adjunction.rightAdjointUniq
    (((T).symm.toAdjunction.comp α).ofNatIsoLeft (coefficientRestriction E F u r hu))
    (r.zuckermanAdjunction.comp (S).symm.toAdjunction)

include hu in
theorem coefficientZuckerman_counit (X : GKModule.{0} Q) (v : ((Γ).obj X).V) :
    GK.linear (r.zuckermanAdjunction.counit.app ((S).functor.obj X))
        (GK.linear ((coefficientZuckerman E F u r hu hP).hom.app X) v) =
      linearMap ((α).counit.app X) v := by
  have hc := comparison_counit_of_equivalences α r.zuckermanAdjunction
    T S (coefficientRestriction E F u r hu) X
  exact congrArg (fun f : (restrictCompactFunctor u).obj ((Γ).obj X) ⟶
    (S).inverse.obj ((S).functor.obj X) ↦ linearMap f v) hc

end ClassicalFPP.ABPTV
