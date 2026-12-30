import ClassicalFPP.ZuckermanHomotopy

noncomputable section
open CategoryTheory
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.Representations
universe u

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {Q : GKCoordinates B g} [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (r : A →ₗ[ℂ] B)

/-- Objectwise right adjoints with natural counits give a natural
isomorphism to the Zuckerman functor on the given diagram. -/
def zuckermanNaturalIso {D : Type*} [Category D]
    (F : D ⥤ Representations.{u} Q) (G : D ⥤ Representations.{u} P)
    (e : ∀ X, (G.obj X).V →ₗ[ℂ] (F.obj X).V)
    (he : ∀ X, IsZuckerman r (F.obj X) (G.obj X) (e X))
    (hn : ∀ {X Y} (f : X ⟶ Y), (e Y).comp (linearMap (G.map f)) =
      (linearMap (F.map f)).comp (e X)) :
    G ≅ F ⋙ zuckermanFunctor.{u,u} hP r := by
  let h (X : D) := isZuckerman_zuckermanModule (P := P) (Q := Q) (F.obj X) hP r
  refine NatIso.ofComponents (fun X ↦ (he X).iso (h X)) ?_
  intro X Y f
  change G.map f ≫ ((he Y).iso (h Y)).hom =
      ((he X).iso (h X)).hom ≫ (h X).map (h Y) (F.map f)
  apply (h Y).hom_ext
  rw [linearMap_comp, ← LinearMap.comp_assoc, IsZuckerman.counit_iso_hom, linearMap_comp,
    ← LinearMap.comp_assoc, IsZuckerman.counit_map, LinearMap.comp_assoc, IsZuckerman.counit_iso_hom]
  exact hn f

end ClassicalFPP.Representations
