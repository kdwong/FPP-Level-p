import ClassicalFPP.BernsteinCompactEvaluation
import ClassicalFPP.BernsteinFiniteHom

noncomputable section

open CategoryTheory WithConv

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "ResT" => Representations.restrictCompact r T
local notation "E" => bernsteinFiniteHomEquiv D hD hDfin S hS hSfin r hP hQ T

private def bernsteinHomComplexIso (J : ChainComplex (Representations.{u} Q) ℕ) :
    ChainComplex.linearYonedaObj (((Ind).mapHomologicalComplex (.down ℕ)).obj J) ℂ T ≅
      J.linearYonedaObj ℂ ResT := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i ↦ (E (J.X i)).toModuleIso) ?_
  intro i j _
  rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change (Ind).obj (J.X i) ⟶ T at f
  change J.d j i ≫ E (J.X i) f = E (J.X j) ((Ind).map (J.d j i) ≫ f)
  exact (bernsteinFiniteHomEquiv_precomp D hD hDfin S hS hSfin r hP hQ T _ (J.d j i) f).symm

variable [EnoughProjectives (Representations.{u} Q)]

/-- Equivariant maps from the left derived Bernstein functor into a finite-dimensional
injective module are computed by applying ordinary restriction to the target. -/
def bernsteinDerivedFiniteHomIso [Injective T] (V : Representations.{u} Q)
    (J : ProjectiveResolution V) (n : ℕ) :
    ModuleCat.of ℂ ((bernsteinDerived D hD hDfin S hS hSfin r hP hQ n).obj V ⟶ T) ≅
      (J.complex.linearYonedaObj ℂ ResT).homology n :=
  bernsteinDerivedHomIsoCochain D hD hDfin S hS hSfin r hP hQ T V J n ≪≫
    HomologicalComplex.homologyMapIso
      (bernsteinHomComplexIso D hD hDfin S hS hSfin r hP hQ T J.complex) n

/-- On a compact pair, contravariant evaluation of left derived Bernstein induction at
a finite-dimensional compact type is Ext into the ordinary restriction of that type. -/
def bernsteinCompactHomIsoExt [HasExt.{u} (Representations.{u} Q)]
    (hfull : Function.Surjective P.inclusion) (hC : RationalComodule.AlgebraicPointsSeparate C)
    (l : WithConv (C →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : C) = 1)
    (V : Representations.{u} Q) (J : ProjectiveResolution V) (n : ℕ) :
    ModuleCat.of ℂ ((bernsteinDerived D hD hDfin S hS hSfin r hP hQ n).obj V ⟶ T) ≅
      ModuleCat.of ℂ (Abelian.Ext V ResT n) := by
  letI := Representations.injective_of_full_compact hfull hC l hl h₁ T
  exact bernsteinDerivedFiniteHomIso D hD hDfin S hS hSfin r hP hQ T V J n ≪≫
    projectiveHomologyIsoExt J ResT n

end ClassicalFPP.PairHecke
