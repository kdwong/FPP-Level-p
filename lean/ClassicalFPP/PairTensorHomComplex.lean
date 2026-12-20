import ClassicalFPP.PairTensorCoherence
import ClassicalFPP.ResolutionExt

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairModule
universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair B g} (hB : AlgebraicPointsSeparate B)
  (T : PairModule.{u} P) [FiniteDimensional ℂ T.V]
  (K : ChainComplex (PairModule.{u} P) ℕ) (V : PairModule.{u} P)

/-- Tensor–Hom transposition in every degree identifies the two equivariant Hom complexes. -/
def tensorHomCochainIso :
    ChainComplex.linearYonedaObj
      (((tensorRight T hB).mapHomologicalComplex (ComplexShape.down ℕ)).obj K) ℂ V ≅
      K.linearYonedaObj ℂ ((tensorRight (finiteDualModule hB T) hB).obj V) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (tensorDualHomLinearEquiv hB T (K.X n) V).toModuleIso) ?_
  intro i j _
  rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact (tensorDualHomLinearEquiv_precomp hB T (K.d j i) f).symm

end ClassicalFPP.PairModule
