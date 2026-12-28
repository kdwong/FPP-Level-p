import ClassicalFPP.HermitianParabolicSquare
import ClassicalFPP.HermitianDualComplexNaturality

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.PairHecke ClassicalFPP.Representations
open ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local reducible] Representations.inflate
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
local notation "ResK" => restrictLieFunctor (P := P.pairCoordinates) (Q := KPair)
  P.k.incl (ip) (hp)
local notation "ResM" => restrictLieFunctor (P := Q.ambientPair) (Q := MPair)
  P.k.incl (iq) (hq)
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

local notation "up" => ComplexShape.up ℕ
local notation "down" => ComplexShape.down ℕ

section Complex

local notation "RKc" => Functor.mapHomologicalComplex (ResK) (up)
local notation "RKd" => Functor.mapHomologicalComplex (ResK) (down)
local notation "RMc" => Functor.mapHomologicalComplex (ResM) (up)
local notation "RMd" => Functor.mapHomologicalComplex (ResM) (down)
local notation "BPc" => Functor.mapHomologicalComplex (BP) (down)
local notation "BKc" => Functor.mapHomologicalComplex (BK) (down)
local notation "HPc" => Functor.mapHomologicalComplex (HP) (up)
local notation "HQc" => Functor.mapHomologicalComplex (HQ) (up)
local notation "HKc" => Functor.mapHomologicalComplex (HK) (up)
local notation "HMc" => Functor.mapHomologicalComplex (HM) (up)
local notation "ZPc" => Functor.mapHomologicalComplex (zuckermanFunctor (Q := Q.ambientPair) (hP)
  Q.restriction.toCoalgHom.toLinearMap) (up)
local notation "ZKc" => Functor.mapHomologicalComplex (ΓK) (up)

set_option maxHeartbeats 300000 in
/-- Ambient Hermitian comparison on a chain complex, followed by compact restriction. -/
def hermitianInductionAmbientRestrictionComplex
    (J : ChainComplex (Representations.{u} Q.ambientPair) ℕ) :
    (RKc).obj ((HPc).obj (((BPc).obj J).op)) ⟶
      (ZKc).obj ((HMc).obj (((RMd).obj J).op)) := by
  let U := (BPc).obj J
  let V := (HQc).obj J.op
  let a : (RKc).obj ((HPc).obj U.op) ⟶ (RKc).obj ((ZPc).obj V) :=
    (RKc).map ((NatIso.mapHomologicalComplex (δP) (up)).hom.app J.op)
  let b : (RKc).obj ((ZPc).obj V) ⟶ (ZKc).obj ((RMc).obj V) :=
    (Functor.mapHomologicalComplexCompIso (eZ) (up)).hom.app V
  let c : (ZKc).obj ((RMc).obj V) ⟶ (ZKc).obj ((HMc).obj (((RMd).obj J).op)) :=
    (ZKc).map ((Functor.mapHomologicalComplexCompIso (eQ) (up)).hom.app J.op)
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 300000 in
/-- Compact Hermitian comparison on the restricted coefficient complex. -/
def hermitianInductionCompactRestrictionComplex
    (J : ChainComplex (Representations.{u} Q.ambientPair) ℕ) :
    (RKc).obj ((HPc).obj (((BPc).obj J).op)) ⟶
      (ZKc).obj ((HMc).obj (((RMd).obj J).op)) := by
  let J₀ := (RMd).obj J
  let U := (BPc).obj J
  let U₀ := (BKc).obj J₀
  let e : (RKd).obj U ≅ U₀ :=
    (Functor.mapHomologicalComplexCompIso (eB) (down)).app J
  let a : (RKc).obj ((HPc).obj U.op) ⟶ (HKc).obj (((RKd).obj U).op) :=
    (Functor.mapHomologicalComplexCompIso (eP) (up)).hom.app U.op
  let b : (HKc).obj (((RKd).obj U).op) ⟶ (HKc).obj U₀.op :=
    (HKc).map ((HomologicalComplex.opFunctor (Representations.{u} (KPair)) (down)).map e.inv.op)
  let c : (HKc).obj U₀.op ⟶ (ZKc).obj ((HMc).obj J₀.op) :=
    (NatIso.mapHomologicalComplex (δK) (up)).hom.app J₀.op
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 500000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Hermitian induction square commutes on the coefficient complexes. -/
theorem hermitianInductionComparison_compactLie_complex
    (J : ChainComplex (Representations.{u} Q.ambientPair) ℕ) :
    Q.hermitianInductionAmbientRestrictionComplex D hD hDfin S hS hSfin hC hB hreal J =
      Q.hermitianInductionCompactRestrictionComplex D hD hDfin S hS hSfin hC hB hreal J := by
  exact HomologicalComplex.hom_ext _ _ fun j ↦
    Q.hermitianInductionComparison_compactLie D hD hDfin S hS hSfin hC hB hreal (J.X j)

end Complex

end ClassicalFPP.ProperThetaStableParabolic
