import ClassicalFPP.HermitianHomologyProjection
import ClassicalFPP.HermitianResolutionComponent
import ClassicalFPP.DerivedRestrictionSquare
import ClassicalFPP.HermitianRestrictionOnHomology
import ClassicalFPP.DualComplexComparison
import ClassicalFPP.HermitianProjectionComparison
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

attribute [local irreducible] derivedHermitianComparisonNatIso

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Let two compact restrictions be related by exact functors on the ambient
and coefficient categories. Suppose the latter preserves projectives and
injectives. If the Hermitian comparison commutes with restriction on homology
of complexes, the derived comparison commutes with both projection
isomorphisms. -/
theorem derivedHermitianComparison_of_restriction
    (δP : (BP).op ⋙ HP ≅ HQ ⋙ ΓP) (δK : (BK).op ⋙ HK ≅ HM ⋙ ΓK)
    (eP : HP ⋙ ResK ≅ ResK.op ⋙ HK) (eQ : HQ ⋙ ResM ≅ ResM.op ⋙ HM)
    (eB : BP ⋙ ResK ≅ ResM ⋙ BK) (eZ : ΓP ⋙ ResK ≅ ResM ⋙ ΓK)
    (hcompat : ∀ (J : ChainComplex (Representations.{u} Q) ℕ) (n : ℕ),
      DualRestrictionOnHomology γP hC hP l hl h₁ γK hK ResK ResM (BP) (BK) (ΓP) (ΓK)
        (HQ) (HM) eP eQ eB eZ δP δK J n)
    (X : Representations.{u} Q) (n : ℕ) :
    (ResK.map (((dP) δP n).hom.app (op X)) ≫
      (RightDerived.projectionIso (ΓP) ResK ResM eZ n).hom.app ((HQ).obj (op X))) ≫
      ((ZKD) n).map (eQ.hom.app (op X)) =
    (eP.hom.app (op (((BPD) n).obj X)) ≫
      (HK).map ((LeftDerived.projectionIso (BP) ResK ResM eB n).inv.app X).op) ≫
      ((dK) δK n).hom.app (op (ResM.obj X)) := by
  let J : ProjectiveResolution X := ProjectiveResolution.of X
  clear_value J
  let J₀ : ProjectiveResolution ((ResM).obj X) := (ResM).mapProjectiveResolution J
  let X₀ := (ResM).obj X
  let I : CategoryTheory.InjectiveResolution ((HQ).obj (op X)) :=
    restrictedHermitianDual_injectiveResolution (γQ) hB (hQ) lB hlB h₁B X J
  let I₀ : CategoryTheory.InjectiveResolution ((HM).obj (op X₀)) :=
    restrictedHermitianDual_injectiveResolution (γM) hB (hM) lB hlB h₁B X₀ J₀
  let q := dualRestrictionOnComplex ResM ResM (HM) (HQ) eQ J.complex
  have hq₀ :=
    restrictedHermitianDual_injectiveResolution_restrict_ι_zero (γQ) hB (hQ) lB hlB h₁B
      (γM) (hM) (ResM) (eQ) X J
  have hpD := derivedHermitianComparison_homology_formula D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB l hl h₁ lB hlB h₁B δP X J n
  have hkD := derivedHermitianComparison_homology_formula D hD hDfin S hS hSfin
    s hK hM γK hC γM hB l hl h₁ lB hlB h₁B δK X₀ J₀ n
  have h := DualRestrictionOnHomology.project
    γP hC hP l hl h₁ γK hK ResK ResM (BP) (BK) (ΓP) (ΓK) (HQ) (HM)
    eP eQ eB eZ δP δK J.complex n (hcompat J.complex n)
  exact derivedSquare_of_resolutions ResK ResM (HP) (HK) (BP) (BK) (ΓP) (ΓK) eP eB eZ
    (eQ.hom.app (op X)) n J I I₀ q hq₀ _ _ _ _ hpD hkD h

end ClassicalFPP.PairHecke
