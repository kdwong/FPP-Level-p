import SharedGK.Subquotients.SubquotientCriterion
import ClassicalFPP.PairHermitianTensorEquiv
import Mathlib.CategoryTheory.Simple

/-! Simplicity under scalar conjugation of a Harish–Chandra pair. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra
open ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.Representations
universe u
variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]
  (γ : PairConjugation P) (sep : AlgebraicPointsSeparate A)

/-- The double conjugation of a morphism agrees with the original map
under the canonical identifications of its source and target. -/
def conjugateTwice : 𝟭 (Representations.{u} P) ≅
    conjugateFunctor γ sep ⋙ conjugateFunctor γ sep :=
  NatIso.ofComponents (conjugatePairDoubleIso γ sep) fun {X Y} f ↦ by
    apply hom_ext
    apply LinearMap.ext
    intro x
    change linearMap (f ≫ (conjugatePairDoubleIso γ sep Y).hom) x =
      linearMap ((conjugatePairDoubleIso γ sep X).hom ≫
        conjugatePairMap γ sep (conjugatePairMap γ sep f)) x
    simp only [linearMap_comp,LinearMap.comp_apply,conjugatePairDoubleIso_hom_apply]
    exact ((conjugatePairMap_apply γ sep (conjugatePairMap γ sep f)
      (ConjugateSpace.of X.V x)).trans
      (congrArg (ConjugateSpace.of (ConjugateSpace Y.V))
        (conjugatePairMap_apply γ sep f x))).symm

theorem conjugateModule_irreducible_iff (X : Representations.{u} P) :
    (X.conjugateModule γ sep).IsIrreducible ↔ X.IsIrreducible := by
  let E := CategoryTheory.Equivalence.mk (conjugateFunctor γ sep) (conjugateFunctor γ sep)
    (conjugateTwice γ sep) (conjugateTwice γ sep).symm
  have hs (Y : Representations.{u} P) : Y.IsIrreducible ↔ Simple Y :=
    Y.simple_iff.trans (GK.simple_iff Y).symm
  exact (hs _).trans ((simple_obj_iff E.functor X).trans (hs X).symm)

end ClassicalFPP.Representations
