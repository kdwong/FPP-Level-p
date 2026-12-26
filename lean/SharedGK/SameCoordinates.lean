import SharedGK.Category
import ClassicalFPP.PairProducts
import Mathlib.CategoryTheory.Abelian.Exact

/-! Independence of the witness exhibiting a fixed algebraic pair.

Two presentations with identical infinitesimal inclusion and identical
adjoint coaction have literally the same vector spaces, coactions, Lie
actions and intertwining linear maps. Only the proof of compatibility
has a different type. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups
namespace ClassicalFPP.PairCoordinates

universe u
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P Q : PairCoordinates A g}

abbrev Same (P Q : PairCoordinates A g) : Prop := P.toGKCoordinates = Q.toGKCoordinates

namespace Same
variable (e : P.Same Q)

def sameActions (e : P.Same Q) (X : GKModule.{u} P) : GKModule.{u} Q where
  V := X.V
  action := X.action
  coaction := X.coaction
  compatible := by
    apply (Q.compatible_iff _ _).mpr
    rw [← e]
    exact (P.compatible_iff _ _).mp X.compatible

/-- Identity on the two actions and on linear maps. -/
def idFunctor (e : P.Same Q) : GKModule.{u} P ⥤ GKModule.{u} Q where
  obj := sameActions e
  map f := GKModule.ofMap (GKModule.linearMap f) (GKModule.morphism_intertwines f)
  map_id _ := GKModule.hom_ext rfl
  map_comp _ _ := GKModule.hom_ext rfl

instance additive : (idFunctor.{u} e).Additive where
  map_add := by intros; exact GKModule.hom_ext rfl

/-- Both composites are identities on objects and maps. -/
def identity (e : P.Same Q) : GKModule.{u} P ≌ GKModule.{u} Q where
  functor := idFunctor e
  inverse := idFunctor (P := Q) (Q := P) e.symm
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦ GKModule.hom_ext rfl)
  counitIso := NatIso.ofComponents (fun Y ↦ Iso.refl Y) (fun _ ↦ GKModule.hom_ext rfl)
  functor_unitIso_comp _ := GKModule.hom_ext rfl

instance equiv : (idFunctor.{u} e).IsEquivalence :=
  inferInstanceAs (identity e).functor.IsEquivalence

instance exactFunctor : (idFunctor.{u} e).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

theorem harishChandra (X : GKModule.{u} P) :
    (sameActions e X).IsHarishChandra ↔ X.IsHarishChandra := by
  rw [GKModule.isHarishChandra_iff, GKModule.isHarishChandra_iff]
  rfl

end Same
end ClassicalFPP.PairCoordinates

namespace ClassicalFPP.ABPTV
variable {K : Type} {g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]

/-- Uniqueness of the coaction on the adjoint representation identifies
the specified coordinates with the canonical coordinates. -/
theorem same_standard (H : HarishChandraPair K g) (P : PairCoordinates H.group.Coord g)
    (hi : P.inclusion = H.embedding) (ha : action H.group P.adjoint = H.adjoint) :
    P.Same (standard H) := by
  have h : P.adjoint = (standard H).adjoint :=
    (rational_iff_unique_coaction.mp H.rational).choose_spec.2 _ ha
  exact congrArg₂ (GKCoordinates.mk (A := H.group.Coord) (g := g)) hi h

end ClassicalFPP.ABPTV
