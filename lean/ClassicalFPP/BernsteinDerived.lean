import ClassicalFPP.BernsteinFunctor
import ClassicalFPP.PairHeckeProjectives
import ClassicalFPP.PairProducts
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.RationalCoinduction
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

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
  {P : AlgebraicPair C g} {Q : AlgebraicPair B g} (r : AlgebraicPair.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

variable [EnoughProjectives (PairModule.{u} Q)]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ

/-- The left derived Bernstein functor on algebraic pair modules. -/
def bernsteinDerived (n : ℕ) : PairModule.{u} Q ⥤ PairModule.{u} P :=
  (Ind).leftDerived n

/-- Any projective resolution computes the left derived Bernstein functor. -/
def bernsteinDerived_isoResolution (X : PairModule.{u} Q) (R : ProjectiveResolution X) (n : ℕ) :
    (bernsteinDerived D hD hDfin S hS hSfin r hP hQ n).obj X ≅
      (((Ind).mapHomologicalComplex (ComplexShape.down ℕ)) ⋙
        HomologicalComplex.homologyFunctor (PairModule.{u} P) (ComplexShape.down ℕ) n).obj R.complex := by
  exact R.isoLeftDerivedObj (Ind) n

end ClassicalFPP.PairHecke

namespace ClassicalFPP.ProperThetaStableParabolic

open PairHecke
open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)

/-- The left-derived normalized cohomological induction of a Levi pair module. -/
def leftCohomologicalInduction (n : ℕ) (Z : PairModule.{u} Q.leviPair) :
    PairModule.{u} P.algebraicPair := by
  letI : EnoughProjectives (PairModule.{u} Q.ambientPair) :=
    PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  let F : PairModule.{u} Q.ambientPair ⥤ PairModule.{u} P.algebraicPair :=
    bernsteinDerived (C := ℂ ⊗[ℝ] A₀) (B := B) (g := ℂ ⊗[ℝ] g₀)
      (P := P.algebraicPair) (Q := Q.ambientPair) D hD hDfin S hS hSfin Q.compactPairRestriction
      P.preservesBracket Q.ambient_preservesBracket n
  exact F.obj (Q.oppositeInducedPair (Q.normalizedLevi Z))

end ClassicalFPP.ProperThetaStableParabolic

