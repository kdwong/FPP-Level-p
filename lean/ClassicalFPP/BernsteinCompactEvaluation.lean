import ClassicalFPP.BernsteinDerived
import ClassicalFPP.CompactInjectives
import ClassicalFPP.LinearYonedaHomology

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
  [EnoughProjectives (Representations.{u} Q)]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ

/-- Equivariant Hom into an injective object computes evaluation of the left derived
Bernstein functors on any projective resolution. -/
def bernsteinDerivedHomIsoCochain (T : Representations.{u} P) [Injective T]
    (V : Representations.{u} Q) (J : ProjectiveResolution V) (n : ℕ) :
    ModuleCat.of ℂ ((DInd n).obj V ⟶ T) ≅
      (ChainComplex.linearYonedaObj (((Ind).mapHomologicalComplex (.down ℕ)).obj J.complex) ℂ T).homology n :=
  ((linearYoneda ℂ _).obj T).mapIso
      (bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ V J n).op.symm ≪≫
    linearYonedaHomologyIso ℂ (((Ind).mapHomologicalComplex (.down ℕ)).obj J.complex) T n

/-- With full compact Lie algebra and normalized averaging, evaluation at any target
is computed by the cochain complex of maps from the Bernstein images of a projective resolution. -/
def bernsteinCompactHomIsoCochain
    (hfull : Function.Surjective P.inclusion) (hC : RationalComodule.AlgebraicPointsSeparate C)
    (l : WithConv (C →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : C) = 1)
    (T : Representations.{u} P) (V : Representations.{u} Q) (J : ProjectiveResolution V) (n : ℕ) :
    ModuleCat.of ℂ ((DInd n).obj V ⟶ T) ≅
      (ChainComplex.linearYonedaObj (((Ind).mapHomologicalComplex (.down ℕ)).obj J.complex) ℂ T).homology n := by
  letI := Representations.injective_of_full_compact hfull hC l hl h₁ T
  exact bernsteinDerivedHomIsoCochain D hD hDfin S hS hSfin r hP hQ T V J n

end ClassicalFPP.PairHecke
