import SharedGK.Modules.Basic
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace ClassicalFPP

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : Type w) [Ring R] [Linear R C]

/-- Linear Hom into an injective object is exact over any scalar ring. -/
theorem injectiveLinearYoneda_preservesHomology (T : C) [hT : Injective T] :
    ((linearYoneda R C).obj T).PreservesHomology := by
  let F := (linearYoneda R C).obj T
  let U := forget (ModuleCat.{v} R)
  have : (F ⋙ U).PreservesEpimorphisms :=
    (Injective.injective_iff_preservesEpimorphisms_yoneda_obj T).mp hT
  have : F.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_preserves_of_reflects F U
  have : PreservesLimitsOfShape WalkingParallelPair (F ⋙ U) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair (yoneda.obj T))
  have : PreservesLimitsOfShape WalkingParallelPair F := preservesLimitsOfShape_of_reflects_of_preserves F U
  exact F.preservesHomology_of_preservesEpis_and_kernels

/-- Equivariant Hom into an injective object commutes with homology, with degrees reversed
in the sense that a chain differential acts by precomposition as a cochain differential. -/
def linearYonedaHomologyIso (K : ChainComplex C ℕ) (T : C) [Injective T] (n : ℕ) :
    ModuleCat.of R (K.homology n ⟶ T) ≅ (K.linearYonedaObj R T).homology n := by
  let F := (linearYoneda R C).obj T
  letI : F.PreservesHomology := injectiveLinearYoneda_preservesHomology R T
  exact F.mapIso (K.homologyOp n).symm ≪≫ ((K.op.sc n).mapHomologyIso F).symm

end ClassicalFPP
