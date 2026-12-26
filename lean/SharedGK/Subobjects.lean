import ClassicalFPP.PairCategory

/-! Subquotients of joint representations. -/

noncomputable section
open CategoryTheory
namespace ClassicalFPP.GKModule

universe u

/-- A subquotient is a quotient of a submodule. Both maps preserve the
Lie action and compact coaction, the inclusion is injective, and the
quotient map is surjective. -/
def IsSubquotient
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : PairCoordinates A g} (X Y : GKModule.{u} P) : Prop :=
  ∃ (N : GKModule.{u} P) (i : N ⟶ Y) (q : N ⟶ X),
    Function.Injective (linearMap i) ∧ Function.Surjective (linearMap q)

end ClassicalFPP.GKModule
