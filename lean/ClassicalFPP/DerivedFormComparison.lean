import ClassicalFPP.CohomologicalHermitianLieComparison
import ClassicalFPP.InducedPairingRestriction
import ClassicalFPP.HermitianFormRestriction

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.PairHecke ClassicalFPP.Representations
open ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local reducible] Representations.inflate Representations.restrictCompact Representations.restrictCompactFunctor

attribute [local irreducible] bernsteinLieRestrictionIso zuckermanLieRestrictionIso
  hermitianInductionComparison completedRestrictionDualIso restrictedHermitianDual_restrictLieNatIso

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (hreal : P.AdjointDefinedOverReal)

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "r" => Q.compactPairRestriction
local notation "s" => Q.compactLiePairRestriction hC
local notation "hP" => P.preservesBracket
local notation "hQ" => Q.ambient_preservesBracket
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hp" => P.compactLiePair_adjoint hC
local notation "hq" => Q.compactLieAtLeviGroup_adjoint hC
local notation "ip" => P.compactLiePair_inclusion hC
local notation "iq" => Q.compactLieAtLeviGroup_inclusion hC
local notation "dp" => P.adjoint_differential
local notation "dq" => Q.ambient_adjoint_differential
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "γQ" => Q.ambientPairConjugation hreal
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "γM" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "ResK" => restrictLieFunctor (P := P.pairCoordinates) (Q := KPair)
  P.k.incl (ip) (hp)
local notation "ResM" => restrictLieFunctor (P := Q.ambientPair) (Q := MPair)
  P.k.incl (iq) (hq)
local notation "HQ" => restrictedHermitianDualFunctor (γQ) hB (hQ)
local notation "HK" => restrictedHermitianDualFunctor (γK) hC (hK)
local notation "hcoord" => fun a ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal a)

local notation "δP" => hermitianInductionComparison (r) (hP) (hQ) (γP) hC (γQ) hB
  (fun _ ↦ rfl) (hcoord)
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (r) (hP) (hQ))
  (completedRestrictionDualIso D hD hDfin S hS hSfin (r) (hP) (hQ) hC hB)
local notation "δK" => hermitianInductionComparison (s) (hK) (hM) (γK) hC (γM) hB
  (fun _ ↦ rfl) (hcoord)
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (s) (hK) (hM))
  (completedRestrictionDualIso D hD hDfin S hS hSfin (s) (hK) (hM) hC hB)
local notation "eP" => restrictedHermitianDual_restrictLieNatIso (γP) P.k.incl
  Subtype.val_injective (ip) (hp) P.compactLieConjugation (fun _ ↦ rfl) hC (hP) (hK)
local notation "eQ" => restrictedHermitianDual_restrictLieNatIso (γQ) P.k.incl
  Subtype.val_injective (iq) (hq) P.compactLieConjugation (fun _ ↦ rfl) hB (hQ) (hM)

section Homology

variable (l : WithConv ((ℂ ⊗[ℝ] A₀) →ₗ[ℂ] ℂ))
  (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : ℂ ⊗[ℝ] A₀) = 1)

local instance : (ResK).PreservesHomology :=
  restrictLie_preservesHomology P.k P.pairCoordinates (KPair) (hP) (hp) (ip) (dp)

section Derived

variable (lB : WithConv (B →ₗ[ℂ] ℂ))
  (hlB : CompactHecke.IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)

variable [EnoughProjectives (Representations.{u} Q.ambientPair)]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]
local instance : EnoughInjectives (Representations.{u} Q.ambientPair) := Representations.enoughInjectives (hQ)
local instance : EnoughInjectives (Representations.{u} (MPair)) := Representations.enoughInjectives (hM)
local instance : (ResM).PreservesHomology :=
  restrictLie_preservesHomology P.k Q.ambientPair (MPair) (hQ) (hq) (iq) (dq)
local instance : (ResM).PreservesInjectiveObjects :=
  restrictLie_preservesInjectiveObjects P.k Q.ambientPair (MPair) (hQ) (hq) (iq) (dq)

local notation "dP" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  (r) (hP) (hQ) (γP) hC (γQ) hB l hl h₁ lB hlB h₁B (δP)
local notation "dK" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  (s) (hK) (hM) (γK) hC (γM) hB l hl h₁ lB hlB h₁B (δK)
local notation "bD" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB lB hlB h₁B
local notation "zD" => Q.zuckermanDerived_compactLieIso hC hB
local notation "BPD" => bernsteinDerived D hD hDfin S hS hSfin (r) (hP) (hQ)
local notation "BKD" => bernsteinDerived D hD hDfin S hS hSfin (s) (hK) (hM)
local notation "ZPD" => zuckermanDerived (hP) (hQ) Q.restriction.toCoalgHom.toLinearMap
local notation "ZKD" => zuckermanDerived (hK) (hM) Q.restriction.toCoalgHom.toLinearMap

set_option allowUnsafeReducibility true in
attribute [local irreducible] derivedHermitianComparisonNatIso
  bernsteinDerived_compactLieIso zuckermanDerived_compactLieIso
  bernsteinFunctor zuckermanFunctor bernsteinDerived zuckermanDerived
  restrictedHermitianDualFunctor

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- With compatible Bernstein–Zuckerman comparisons, the pairing induced from
the ambient coefficient agrees with the compact pairing after restriction. -/
theorem derivedHermitianInductionFormMap_compactLie
    (X : Representations.{u} Q.ambientPair) (n : ℕ)
    (E : (BPD) n ≅ (ZPD) n) (E₀ : (BKD) n ≅ (ZKD) n)
    (hE : (ResK).map (E.hom.app X) ≫ ((zD) n).hom.app X =
      ((bD) n).hom.app X ≫ E₀.hom.app ((ResM).obj X))
    (f : X ⟶ (HQ).obj (op X)) :
    ((bD) n).inv.app X ≫ (ResK).map
      (bernsteinDerivedFormMap D hD hDfin S hS hSfin (r) (hP) (hQ)
        (γP) hC (γQ) hB E ((dP) n) f) ≫
      (eP).hom.app (op (((BPD) n).obj X)) ≫ (HK).map (((bD) n).inv.app X).op =
    bernsteinDerivedFormMap D hD hDfin S hS hSfin (s) (hK) (hM)
      (γK) hC (γM) hB E₀ ((dK) n) ((ResM).map f ≫ (eQ).hom.app (op X)) := by
  exact HomologyComparison.induced_pairing_of_comparisons
    ((ZPD) n) ((ZKD) n) (ResK) (ResM) ((zD) n) (((bD) n).app X)
    ((eP).hom.app (op (((BPD) n).obj X))) ((HK).map (((bD) n).inv.app X).op)
    (E.hom.app X) (((dP) n).app (op X))
    (E₀.hom.app ((ResM).obj X)) (((dK) n).app (op ((ResM).obj X)))
    f ((eQ).hom.app (op X)) hE
    (Q.derivedHermitianInductionComparison_compactLie D hD hDfin S hS hSfin
      hC hB hreal l hl h₁ lB hlB h₁B X n)

end Derived

end Homology

end ClassicalFPP.ProperThetaStableParabolic
