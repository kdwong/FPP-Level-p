import SharedGK.Normalization
import ClassicalFPP.BernsteinFunctor
import ClassicalFPP.PairHeckeProjectives
import ClassicalFPP.PairHeckeRestriction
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
  {P : PairCoordinates C g} {Q : PairCoordinates B g} (r : PairCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

variable [EnoughProjectives (GKModule.{u} Q)]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ

/-- The left derived Bernstein functor on algebraic joint modules. -/
def bernsteinDerived (n : ℕ) : GKModule.{u} Q ⥤ GKModule.{u} P :=
  (Ind).leftDerived n

/-- Any projective resolution computes the left derived Bernstein functor. -/
def bernsteinDerived_isoResolution (X : GKModule.{u} Q) (R : ProjectiveResolution X) (n : ℕ) :
    (bernsteinDerived D hD hDfin S hS hSfin r hP hQ n).obj X ≅
      (((Ind).mapHomologicalComplex (ComplexShape.down ℕ)) ⋙
        HomologicalComplex.homologyFunctor (GKModule.{u} P) (ComplexShape.down ℕ) n).obj R.complex := by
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

/-- The left-derived normalized cohomological induction on objects and morphisms. -/
def leftCohomologicalInductionFunctor (n : ℕ) :
    GKModule.{u} Q.leviPair ⥤ GKModule.{u} P.pairCoordinates := by
  letI : EnoughProjectives (GKModule.{u} Q.ambientPair) :=
    PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  let F : GKModule.{u} Q.ambientPair ⥤ GKModule.{u} P.pairCoordinates :=
    bernsteinDerived (C := ℂ ⊗[ℝ] A₀) (B := B) (g := ℂ ⊗[ℝ] g₀)
      (P := P.pairCoordinates) (Q := Q.ambientPair) D hD hDfin S hS hSfin Q.compactPairRestriction
      P.preservesBracket Q.ambient_preservesBracket n
  exact Q.normalizedInductionFunctor ⋙ F

/-- Its value on an inducing module. -/
def leftCohomologicalInduction (n : ℕ) (Z : GKModule.{u} Q.leviPair) :
    GKModule.{u} P.pairCoordinates :=
  (Q.leftCohomologicalInductionFunctor D hD hDfin S hS hSfin n).obj Z

@[simp] theorem leftCohomologicalInductionFunctor_obj (n : ℕ) (Z : GKModule.{u} Q.leviPair) :
    (Q.leftCohomologicalInductionFunctor D hD hDfin S hS hSfin n).obj Z =
      Q.leftCohomologicalInduction D hD hDfin S hS hSfin n Z := rfl

end ClassicalFPP.ProperThetaStableParabolic
