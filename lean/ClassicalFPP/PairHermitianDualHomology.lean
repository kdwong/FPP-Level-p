import ClassicalFPP.PairHermitianDualExact
import ClassicalFPP.BernsteinDerived
import Mathlib.Algebra.Homology.Opposite

noncomputable section

open CategoryTheory Opposite WithConv ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairModule

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair B g} (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "D" => restrictedHermitianDualFunctor γ hB hP

/-- The rational Hermitian dual of chain homology is the cohomology of the dual complex. -/
def restrictedHermitianDual_homologyIso (K : ChainComplex (PairModule.{u} P) ℕ) (n : ℕ) :
    (D).obj (op (K.homology n)) ≅ (((D).mapHomologicalComplex (.up ℕ)).obj K.op).homology n := by
  letI : (D).PreservesHomology := restrictedHermitianDualFunctor_preservesHomology γ hB hP l hl h₁
  exact (D).mapIso (K.homologyOp n).symm ≪≫ ((K.op.sc n).mapHomologyIso D).symm

end ClassicalFPP.PairModule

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
  [EnoughProjectives (PairModule.{u} Q)]
  (γ : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (l : WithConv (C →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : C) = 1)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "H" => PairModule.restrictedHermitianDualFunctor γ hC hP

/-- The Hermitian dual of a derived Bernstein module is computed by the duals of the
Bernstein images of a projective resolution. -/
def bernsteinDerivedHermitianDualIsoCohomology (X : PairModule.{u} Q)
    (R : ProjectiveResolution X) (n : ℕ) :
    (H).obj (op ((DInd n).obj X)) ≅
      (((H).mapHomologicalComplex (.up ℕ)).obj
        ((((Ind).mapHomologicalComplex (.down ℕ)).obj R.complex).op)).homology n :=
  (H).mapIso (bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X R n).op.symm ≪≫
    PairModule.restrictedHermitianDual_homologyIso γ hC hP l hl h₁ _ n

end ClassicalFPP.PairHecke

