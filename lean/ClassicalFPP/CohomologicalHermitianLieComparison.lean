import ClassicalFPP.DerivedHermitianByComponents
import ClassicalFPP.HermitianInductionCompactRestriction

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

local notation "𝔤" => ℂ ⊗[ℝ] g₀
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
local notation "HP" => restrictedHermitianDualFunctor (γP) hC (hP)
local notation "HQ" => restrictedHermitianDualFunctor (γQ) hB (hQ)
local notation "HK" => restrictedHermitianDualFunctor (γK) hC (hK)
local notation "HM" => restrictedHermitianDualFunctor (γM) hB (hM)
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
local notation "eZ" => zuckermanLieRestrictionIso P.k (r) (s) rfl hB
  (hP) (hQ) (hp) (hq) (ip) (iq) (dp) (dq) (hK)
local notation "hconj" => P.pairCoordinates.inclusion_conjugateTangent (hP) (dp)
  (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤))
local notation "eB" => bernsteinLieRestrictionIso D hD hDfin S hS hSfin P.k (s)
  (hP) (hK) (hM) (hp) (hq) (ip) (iq) hC (dp) (hconj) (r) (hQ) rfl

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

attribute [local irreducible] derivedHermitianComparisonNatIso
  LeftDerived.projectionIso RightDerived.projectionIso

set_option maxHeartbeats 800000 in
/-- The derived ambient Hermitian comparison followed by compact restriction. -/
def derivedHermitianAmbientRestriction
    (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    (ResK).obj ((HP).obj (op (((BPD) n).obj X))) ⟶
      ((ZKD) n).obj ((HM).obj (op ((ResM).obj X))) := by
  let a : (ResK).obj ((HP).obj (op (((BPD) n).obj X))) ⟶
      (ResK).obj (((ZPD) n).obj ((HQ).obj (op X))) :=
    (ResK).map (((dP) n).hom.app (op X))
  let b : (ResK).obj (((ZPD) n).obj ((HQ).obj (op X))) ⟶
      ((ZKD) n).obj ((ResM).obj ((HQ).obj (op X))) :=
    ((zD) n).hom.app ((HQ).obj (op X))
  let c : ((ZKD) n).obj ((ResM).obj ((HQ).obj (op X))) ⟶
      ((ZKD) n).obj ((HM).obj (op ((ResM).obj X))) :=
    ((ZKD) n).map ((eQ).hom.app (op X))
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 800000 in
/-- The compact derived Hermitian comparison after the Bernstein restriction isomorphism. -/
def derivedHermitianCompactRestriction
    (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    (ResK).obj ((HP).obj (op (((BPD) n).obj X))) ⟶
      ((ZKD) n).obj ((HM).obj (op ((ResM).obj X))) := by
  let a : (ResK).obj ((HP).obj (op (((BPD) n).obj X))) ⟶
      (HK).obj (op ((ResK).obj (((BPD) n).obj X))) :=
    (eP).hom.app (op (((BPD) n).obj X))
  let b : (HK).obj (op ((ResK).obj (((BPD) n).obj X))) ⟶
      (HK).obj (op (((BKD) n).obj ((ResM).obj X))) :=
    (HK).map (((bD) n).inv.app X).op
  let c : (HK).obj (op (((BKD) n).obj ((ResM).obj X))) ⟶
      ((ZKD) n).obj ((HM).obj (op ((ResM).obj X))) :=
    ((dK) n).hom.app (op ((ResM).obj X))
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical Hermitian comparison of the derived induction functors
commutes with restriction to the compact Lie algebra. -/
theorem derivedHermitianInductionComparison_compactLie
    (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    Q.derivedHermitianAmbientRestriction D hD hDfin S hS hSfin hC hB hreal
        l hl h₁ lB hlB h₁B X n =
      Q.derivedHermitianCompactRestriction D hD hDfin S hS hSfin hC hB hreal
        l hl h₁ lB hlB h₁B X n := by
  let _ : (ResM).PreservesProjectiveObjects :=
    Q.restrictLeviToCompactLie_preservesProjectiveObjects hC hB lB hlB h₁B
  have h := derivedHermitianComparison_of_components D hD hDfin S hS hSfin
    (P := P.pairCoordinates) (Q := Q.ambientPair) (K := KPair) (M := MPair)
    (r) (s) (hP) (hQ) (hK) (hM) hC hB (γP) (γQ) (γK) (γM)
    l hl h₁ lB hlB h₁B (ResK) (ResM) (δP) (δK) (eP) (eQ) (eB) (eZ)
    (Q.hermitianInductionComparison_compactLie D hD hDfin S hS hSfin hC hB hreal) X n
  exact h

end Derived

end Homology

end ClassicalFPP.ProperThetaStableParabolic
