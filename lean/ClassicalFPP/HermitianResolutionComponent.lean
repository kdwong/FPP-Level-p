import ClassicalFPP.DerivedHermitianNaturality
import ClassicalFPP.DualComplexComparison
import ClassicalFPP.HermitianProjectionComparison

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke

open Representations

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
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (lC : WithConv (C →ₗ[ℂ] ℂ)) (hlC : IsLeftIntegral lC) (h₁C : lC (1 : C) = 1)
  (lB : WithConv (B →ₗ[ℂ] ℂ)) (hlB : IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "H" => restrictedHermitianDualFunctor γP hC hP
local notation "L" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor restrictedHermitianDualFunctor


local notation "dP" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B

variable [EnoughInjectives (Representations.{u} Q)]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Formula for a derived Hermitian comparison in terms of the chain map
on any prescribed projective resolution and its Hermitian dual. -/
theorem derivedHermitianComparison_homology_formula
    (δ : (Ind).op ⋙ H ≅ L ⋙ Γ)
    (X : Representations.{u} Q) (J : ProjectiveResolution X) (n : ℕ) :
    let I := restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X J
    let U := ((Ind).mapHomologicalComplex (.down ℕ)).obj J.complex
    let η := HomologyComparison.dualComparisonOnComplex (Ind) (Γ) (H) (L) δ J.complex
    let u := restrictedHermitianDual_homologyIso γP hC hP lC hlC h₁C U n
    ((dP) δ n).hom.app (op X) =
      (H).map (J.isoLeftDerivedObj (Ind) n).inv.op ≫
        (u.hom ≫ HomologicalComplex.homologyMap η n) ≫ (I.isoRightDerivedObj (Γ) n).inv := by
  intro I U η u
  exact (derivedHermitianComparisonNatIso_hom_app_resolution D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B δ X J n).trans
    (HomologyComparison.group_middle_map ((H).map (J.isoLeftDerivedObj (Ind) n).inv.op)
      u.hom (HomologicalComplex.homologyMap η n) (I.isoRightDerivedObj (Γ) n).inv)

end ClassicalFPP.PairHecke
