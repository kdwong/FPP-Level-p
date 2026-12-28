import ClassicalFPP.DerivedHermitianRestriction
import ClassicalFPP.HermitianHomologyByComponents
import ClassicalFPP.DerivedHermitianNaturality

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule
open ClassicalFPP.Representations ClassicalFPP.RationalInduction
open ClassicalFPP.HomologyComparison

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
  {k : Type u} [LieRing k] [LieAlgebra ℂ k]
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {K : GKCoordinates C k} [K.Presentation] {M : GKCoordinates B k} [M.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction K M)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
  (hM : EnvelopingCoaction.PreservesBracket M.adjoint)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (γP : PairConjugation P) (γQ : PairConjugation Q)
  (γK : PairConjugation K) (γM : PairConjugation M)
  (l : WithConv (C →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : C) = 1)
  (lB : WithConv (B →ₗ[ℂ] ℂ)) (hlB : IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)
  [EnoughProjectives (Representations.{u} Q)] [EnoughProjectives (Representations.{u} M)]
  (ResK : Representations.{u} P ⥤ Representations.{u} K)
  (ResM : Representations.{u} Q ⥤ Representations.{u} M)
  [ResK.Additive] [ResM.Additive] [ResK.PreservesHomology] [ResM.PreservesHomology]
  [ResM.PreservesProjectiveObjects] [ResM.PreservesInjectiveObjects]

variable [EnoughInjectives (Representations.{u} Q)] [EnoughInjectives (Representations.{u} M)]

local notation "HP" => restrictedHermitianDualFunctor (γP) hC (hP)
local notation "HQ" => restrictedHermitianDualFunctor (γQ) hB (hQ)
local notation "HK" => restrictedHermitianDualFunctor (γK) hC (hK)
local notation "HM" => restrictedHermitianDualFunctor (γM) hB (hM)
local notation "BP" => bernsteinFunctor D hD hDfin S hS hSfin (r) (hP) (hQ)
local notation "BK" => bernsteinFunctor D hD hDfin S hS hSfin (s) (hK) (hM)
local notation "ΓP" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "ΓK" => zuckermanFunctor (Q := M) hK s.coordinate.toCoalgHom.toLinearMap
local notation "dP" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  (r) (hP) (hQ) (γP) hC (γQ) hB l hl h₁ lB hlB h₁B
local notation "dK" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  (s) (hK) (hM) (γK) hC (γM) hB l hl h₁ lB hlB h₁B
local notation "BPD" => bernsteinDerived D hD hDfin S hS hSfin (r) (hP) (hQ)
local notation "BKD" => bernsteinDerived D hD hDfin S hS hSfin (s) (hK) (hM)
local notation "ZPD" => zuckermanDerived (hP) (hQ) r.coordinate.toCoalgHom.toLinearMap
local notation "ZKD" => zuckermanDerived (hK) (hM) s.coordinate.toCoalgHom.toLinearMap

set_option allowUnsafeReducibility true in
attribute [local irreducible] derivedHermitianComparisonNatIso
  DualRestrictionOnHomology bernsteinFunctor zuckermanFunctor restrictedHermitianDualFunctor

set_option maxHeartbeats 480000 in
set_option backward.isDefEq.respectTransparency false in
/-- The underived square on objects implies the square in all derived
degrees, for arbitrary compatible pairs and exact restriction functors. -/
theorem derivedHermitianComparison_of_components
    (δP : (BP).op ⋙ HP ≅ HQ ⋙ ΓP) (δK : (BK).op ⋙ HK ≅ HM ⋙ ΓK)
    (eP : HP ⋙ ResK ≅ ResK.op ⋙ HK) (eQ : HQ ⋙ ResM ≅ ResM.op ⋙ HM)
    (eB : BP ⋙ ResK ≅ ResM ⋙ BK) (eZ : ΓP ⋙ ResK ≅ ResM ⋙ ΓK)
    (h : ∀ X : Representations.{u} Q,
      (ResK.map (δP.hom.app (op X)) ≫ eZ.hom.app ((HQ).obj (op X))) ≫
        (ΓK).map (eQ.hom.app (op X)) =
      (eP.hom.app (op ((BP).obj X)) ≫ (HK).map (eB.inv.app X).op) ≫
        δK.hom.app (op (ResM.obj X)))
    (X : Representations.{u} Q) (n : ℕ) :
    (ResK.map (((dP) δP n).hom.app (op X)) ≫
      (RightDerived.projectionIso (ΓP) ResK ResM eZ n).hom.app ((HQ).obj (op X))) ≫
      ((ZKD) n).map (eQ.hom.app (op X)) =
    (eP.hom.app (op (((BPD) n).obj X)) ≫
      (HK).map ((LeftDerived.projectionIso (BP) ResK ResM eB n).inv.app X).op) ≫
      ((dK) δK n).hom.app (op (ResM.obj X)) := by
  refine derivedHermitianComparison_of_restriction D hD hDfin S hS hSfin
    (P := P) (Q := Q) (K := K) (M := M) r s hP hQ hK hM hC hB γP γQ γK γM
    l hl h₁ lB hlB h₁B ResK ResM δP δK eP eQ eB eZ ?_ X n
  intro J j
  exact dualRestrictionOnHomology_of_components
    γP hC hP l hl h₁ γK hK ResK ResM (BP) (BK) (ΓP) (ΓK) (HQ) (HM)
    eP eQ eB eZ δP δK h J j

end ClassicalFPP.PairHecke
