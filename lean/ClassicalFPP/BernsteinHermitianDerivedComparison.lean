import ClassicalFPP.PairHermitianDualHomology
import ClassicalFPP.PairHermitianDualResolution
import ClassicalFPP.ZuckermanDerived

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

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
  [EnoughProjectives (GKModule.{u} Q)]
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (lC : WithConv (C →ₗ[ℂ] ℂ)) (hlC : IsLeftIntegral lC) (h₁C : lC (1 : C) = 1)
  (lB : WithConv (B →ₗ[ℂ] ℂ)) (hlB : IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "H" => GKModule.restrictedHermitianDualFunctor γP hC hP
local notation "L" => GKModule.restrictedHermitianDualFunctor γQ hB hQ
local notation "Γ" => GKModule.zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => GKModule.zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap

set_option maxHeartbeats 900000 in
/-- A natural Hermitian-duality comparison in degree zero gives the comparison
of derived Bernstein and Zuckerman modules in every degree. -/
def derivedHermitianComparison_of_natIso (η : (Ind).op ⋙ H ≅ L ⋙ Γ)
    (X : GKModule.{u} Q) (R : ProjectiveResolution X) (n : ℕ) :
    (H).obj (op ((DInd n).obj X)) ≅ (RΓ n).obj ((L).obj (op X)) := by
  letI := GKModule.enoughInjectives hQ
  let I := GKModule.restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X R
  let E := (NatIso.mapHomologicalComplex η (.up ℕ)).app R.complex.op
  let α := bernsteinDerivedHermitianDualIsoCohomology D hD hDfin S hS hSfin r hP hQ γP hC lC hlC h₁C X R n
  let β := HomologicalComplex.homologyMapIso E n
  let ω := (I.isoRightDerivedObj Γ n).symm
  exact α ≪≫ β ≪≫ ω

end ClassicalFPP.PairHecke
