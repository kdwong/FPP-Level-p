import ClassicalFPP.HermitianRestrictionSquare
import ClassicalFPP.HermitianParabolicEvaluation

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.PairHecke ClassicalFPP.Representations
open ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local reducible] Representations.restrictLieFunctor Representations.inflate
  Representations.restrictCompact Representations.restrictCompactFunctor Langlands.HarishChandra.ofActions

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
local notation "ResK" => restrictLieFunctor P.k.incl (ip) (hp)
local notation "ResM" => restrictLieFunctor P.k.incl (iq) (hq)
local notation "HP" => restrictedHermitianDualFunctor (γP) hC (hP)
local notation "HQ" => restrictedHermitianDualFunctor (γQ) hB (hQ)
local notation "HK" => restrictedHermitianDualFunctor (γK) hC (hK)
local notation "HM" => restrictedHermitianDualFunctor (γM) hB (hM)
local notation "BP" => bernsteinFunctor D hD hDfin S hS hSfin (r) (hP) (hQ)
local notation "BK" => bernsteinFunctor D hD hDfin S hS hSfin (s) (hK) (hM)
local notation "zP" => restrictCompactZuckermanAdjunction (r) (hP)
local notation "zK" => restrictCompactZuckermanAdjunction (s) (hK)
local notation "ΓK" => zuckermanFunctor (Q := MPair) (hK) Q.restriction.toCoalgHom.toLinearMap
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

section RestrictionSquare

local notation "ΓP₀" => zuckermanFunctor (Q := Q.ambientPair) (hP)
  Q.restriction.toCoalgHom.toLinearMap

set_option maxHeartbeats 200000 in
/-- The ambient Hermitian comparison followed by compact Lie restriction. -/
def hermitianInductionAmbientRestriction (X : Representations.{u} Q.ambientPair) :
    (ResK).obj ((HP).obj (op ((BP).obj X))) ⟶ (ΓK).obj ((HM).obj (op ((ResM).obj X))) := by
  let a : (ResK).obj ((HP).obj (op ((BP).obj X))) ⟶
      (ResK).obj ((ΓP₀).obj ((HQ).obj (op X))) := (ResK).map ((δP).hom.app (op X))
  let b : (ResK).obj ((ΓP₀).obj ((HQ).obj (op X))) ⟶
      (ΓK).obj ((ResM).obj ((HQ).obj (op X))) := (eZ).hom.app ((HQ).obj (op X))
  let c : (ΓK).obj ((ResM).obj ((HQ).obj (op X))) ⟶
      (ΓK).obj ((HM).obj (op ((ResM).obj X))) := (ΓK).map ((eQ).hom.app (op X))
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 200000 in
/-- The compact Hermitian comparison after restriction of the Bernstein dual. -/
def hermitianInductionCompactRestriction (X : Representations.{u} Q.ambientPair) :
    (ResK).obj ((HP).obj (op ((BP).obj X))) ⟶ (ΓK).obj ((HM).obj (op ((ResM).obj X))) := by
  let a : (ResK).obj ((HP).obj (op ((BP).obj X))) ⟶
      (HK).obj (op ((ResK).obj ((BP).obj X))) := (eP).hom.app (op ((BP).obj X))
  let b : (HK).obj (op ((ResK).obj ((BP).obj X))) ⟶
      (HK).obj (op ((BK).obj ((ResM).obj X))) := (HK).map ((eB).inv.app X).op
  let c : (HK).obj (op ((BK).obj ((ResM).obj X))) ⟶
      (ΓK).obj ((HM).obj (op ((ResM).obj X))) := (δK).hom.app (op ((ResM).obj X))
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 750000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Hermitian induction comparison commutes with restriction to the compact
Lie algebra and the canonical Bernstein and Zuckerman restriction isomorphisms. -/
theorem hermitianInductionComparison_compactLie (X : Representations.{u} Q.ambientPair) :
    hermitianInductionAmbientRestriction (Q := Q) (D := D) (hD := hD) (hDfin := hDfin)
        (S := S) (hS := hS) (hSfin := hSfin) (hC := hC) (hB := hB) (hreal := hreal) X =
      hermitianInductionCompactRestriction (Q := Q) (D := D) (hD := hD) (hDfin := hDfin)
        (S := S) (hS := hS) (hSfin := hSfin) (hC := hC) (hB := hB) (hreal := hreal) X := by
  exact comparison_of_compatible_restrictions D hD hDfin S hS hSfin P.k
    (P := P.pairCoordinates) (Q := Q.ambientPair) (P₀ := KPair) (Q₀ := MPair)
    (r) (s) rfl (hP) (hQ) (hK) (hM) (hp) (hq) (ip) (iq) hC hB (dp) (dq) (hconj)
    (γP) (γQ) (fun _ ↦ rfl) (hcoord) (hcoord) P.compactLieConjugation
    (fun _ ↦ rfl) (fun _ ↦ rfl) X


end RestrictionSquare

end ClassicalFPP.ProperThetaStableParabolic
