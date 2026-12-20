import ClassicalFPP.ResolutionExt
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Projective.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace ClassicalFPP

universe u v r
variable (R : Type r) [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

/-- Postcomposition makes the Hom cochain complex covariant in its coefficient. -/
def homCochainFunctor (K : ChainComplex C ℕ) : C ⥤ CochainComplex (ModuleCat.{v} R) ℕ where
  obj Y := K.linearYonedaObj R Y
  map a := linearYonedaObjPostcomp (R := R) K a
  map_id Y := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact Category.comp_id f
  map_comp a b := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (Category.assoc f a b).symm

instance homCochainFunctor_additive (K : ChainComplex C ℕ) : (homCochainFunctor R K).Additive where
  map_add := by
    intro X Y a b
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change (f : K.X n ⟶ X) ≫ (a + b) = f ≫ a + f ≫ b
    exact Preadditive.comp_add _ _ _ f a b

/-- Linear Hom from a projective object is exact over any scalar ring. -/
theorem projectiveLinearCoyoneda_preservesHomology (X : C) [hX : Projective X] :
    ((linearCoyoneda R C).obj (op X)).PreservesHomology := by
  let F := (linearCoyoneda R C).obj (op X)
  let U := forget (ModuleCat.{v} R)
  have : (F ⋙ U).PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj X).mp hX
  have : F.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_preserves_of_reflects F U
  have : PreservesLimitsOfShape WalkingParallelPair (F ⋙ U) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair (coyoneda.obj (op X)))
  have : PreservesLimitsOfShape WalkingParallelPair F := preservesLimitsOfShape_of_reflects_of_preserves F U
  exact F.preservesHomology_of_preservesEpis_and_kernels

/-- A complex of projectives sends coefficient short exact sequences to actual
short exact sequences of Hom cochain complexes. -/
theorem projectiveHomCochainFunctor_map_shortExact (K : ChainComplex C ℕ)
    (hK : ∀ n, Projective (K.X n)) (S : ShortComplex C) (hS : S.ShortExact) :
    (S.map (homCochainFunctor R K)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  letI := hK n
  let F := (linearCoyoneda R C).obj (op (K.X n))
  letI : F.PreservesHomology := projectiveLinearCoyoneda_preservesHomology R (K.X n)
  letI : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  letI : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  change (S.map F).ShortExact
  exact hS.map_of_exact F

end ClassicalFPP
