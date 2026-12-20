import ClassicalFPP.LinearYonedaHomology
import ClassicalFPP.ResolutionExt
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace ClassicalFPP

universe u v r
variable (R : Type r) [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  {Y : C}

/-- Precomposition gives the actual injective Hom cochain functor in its
contravariant coefficient. -/
def injectiveHomCochainFunctor (I : InjectiveResolution Y) :
    Cᵒᵖ ⥤ CochainComplex (ModuleCat.{v} R) ℕ where
  obj X := injectiveExtCochains (R := R) I X.unop
  map a := injectiveExtCochainPrecomp (R := R) I a.unop
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact Category.id_comp f
  map_comp a b := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact Category.assoc _ _ _

instance injectiveHomCochainFunctor_additive (I : InjectiveResolution Y) :
    (injectiveHomCochainFunctor R I).Additive where
  map_add := by
    intro X Z a b
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change (a.unop + b.unop) ≫ f = a.unop ≫ f + b.unop ≫ f
    exact Preadditive.add_comp _ _ _ _ _ _

/-- The actual injective Hom functor sends any coefficient short exact
sequence to its contravariant short exact cochain sequence. -/
theorem injectiveHomCochainFunctor_map_shortExact (I : InjectiveResolution Y)
    (S : ShortComplex C) (hS : S.ShortExact) :
    (S.op.map (injectiveHomCochainFunctor R I)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  letI := I.injective n
  let F := (linearYoneda R C).obj (I.cocomplex.X n)
  letI : F.PreservesHomology := injectiveLinearYoneda_preservesHomology R (I.cocomplex.X n)
  letI : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  letI : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  change (S.op.map F).ShortExact
  exact hS.op.map_of_exact F

end ClassicalFPP
