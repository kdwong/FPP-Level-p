import ClassicalFPP.HermitianInductionCompactEvaluation
import ClassicalFPP.CompactLieHermitianConjugation
import ClassicalFPP.CompactBernsteinComparison
import ClassicalFPP.HermitianDualComplexNaturality
import ClassicalFPP.DerivedHermitianNaturality
import ClassicalFPP.RightDerivedCoherence
import ClassicalFPP.HermitianFormRestriction
import ClassicalFPP.BernsteinZuckermanAmbientComparison

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.PairHecke ClassicalFPP.GKModule
open ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local reducible] GKModule.inflate

attribute [local irreducible] bernsteinLieRestrictionIso zuckermanLieRestrictionIso
  hermitianInductionComparison completedRestrictionDualIso restrictedHermitianDual_restrictLieNatIso

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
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

set_option maxHeartbeats 500000 in
set_option maxRecDepth 6000 in
/-- The ordinary Hermitian comparisons have the same evaluation after compact
Lie restriction and transport of a compact inducing generator. -/
theorem hermitianInductionComparison_compactLie_evaluation
    (X : GKModule.{u} Q.ambientPair) (ξ : ((HP).obj (op ((BP).obj X))).V) (x : X.V) :
    let Xₖ := (ResM).obj X
    let V := (BP).obj X
    let Vₖ := (BK).obj Xₖ
    let F := (eP).hom.app (op V) ≫ (HK).map ((eB).inv.app X).op
    let g := ((zP).homEquiv ((HP).obj (op V)) ((HQ).obj (op X))).symm ((δP).hom.app (op X))
    let gₖ := ((zK).homEquiv ((HK).obj (op Vₖ)) ((HM).obj (op Xₖ))).symm ((δK).hom.app (op Xₖ))
    restrictedHermitianEvaluation X (γQ) hB (hQ) (linearMap g ξ) x =
      restrictedHermitianEvaluation Xₖ (γM) hB (hM) (linearMap gₖ (linearMap F ξ)) x := by
  intro Xₖ V Vₖ F g gₖ
  let Y := (HP).obj (op V)
  let Yₖ := (HK).obj (op Vₖ)
  let ξₖ := linearMap F ξ
  let ca := inverseCut_eventually_id D hD (conjugateModule Y (γP) hC).coaction
    (ConjugateSpace.of Y.V ξ)
  let cb := inverseCut_eventually_id D hD (conjugateModule Yₖ (γK) hC).coaction
    (ConjugateSpace.of Yₖ.V ξₖ)
  let t := ca.choose ∪ cb.choose
  let k := CompactHecke.localUnit D hD t
  let v := bernsteinTmul D hD hDfin S hS hSfin (r) (hP) (hQ) X
    (PairHecke.compactInclusion D hD hDfin P.pairCoordinates (hP) k) x
  let vₖ := bernsteinTmul D hD hDfin S hS hSfin (s) (hK) (hM) Xₖ
    (PairHecke.compactInclusion D hD hDfin (KPair) (hK) k) x
  have hv : linearMap ((eB).inv.app X) vₖ = v :=
    bernsteinLieRestrictionIso_inv_compactGenerator D hD hDfin S hS hSfin P.k (s)
      (hP) (hK) (hM) (hp) (hq) (ip) (iq) X hC (dp) (hconj) (r) (hQ) rfl k x
  have hG := hermitianInductionComparison_compactEvaluation_of_fixedCut D hD hDfin S hS hSfin
    (r) (hP) (hQ) (γP) hC (γQ) hB (fun _ ↦ rfl) (hcoord) X ξ x t (ca.choose_spec t Finset.subset_union_left)
  have hKval := hermitianInductionComparison_compactEvaluation_of_fixedCut D hD hDfin S hS hSfin
    (s) (hK) (hM) (γK) hC (γM) hB (fun _ ↦ rfl) (hcoord) Xₖ ξₖ x t (cb.choose_spec t Finset.subset_union_right)
  calc
    _ = restrictedHermitianEvaluation V (γP) hC (hP) ξ v := hG
    _ = restrictedHermitianEvaluation ((ResK).obj V) (γK) hC (hK)
        (linearMap ((eP).hom.app (op V)) ξ) (linearMap ((eB).inv.app X) vₖ) :=
      ((restrictedHermitianDual_restrictLieNatIso_evaluation (γP) P.k.incl
        Subtype.val_injective (ip) (hp) P.compactLieConjugation (fun _ ↦ rfl) hC (hP) (hK)
        V ξ (linearMap ((eB).inv.app X) vₖ)).trans
          (congrArg (restrictedHermitianEvaluation V (γP) hC (hP) ξ) hv)).symm
    _ = restrictedHermitianEvaluation Vₖ (γK) hC (hK) ξₖ vₖ :=
      (restrictedHermitianDualFunctor_evaluation (γK) hC (hK)
        ((eB).inv.app X) (linearMap ((eP).hom.app (op V)) ξ) vₖ).symm
    _ = _ := hKval.symm

section RestrictionSquare

set_option allowUnsafeReducibility true in
attribute [local reducible] GKModule.restrictCompact GKModule.restrictCompactFunctor

local notation "ΓP₀" => zuckermanFunctor (Q := Q.ambientPair) (hP)
  Q.restriction.toCoalgHom.toLinearMap

set_option maxHeartbeats 200000 in
/-- The ambient Hermitian comparison followed by compact Lie restriction. -/
def hermitianInductionAmbientRestriction (X : GKModule.{u} Q.ambientPair) :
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
def hermitianInductionCompactRestriction (X : GKModule.{u} Q.ambientPair) :
    (ResK).obj ((HP).obj (op ((BP).obj X))) ⟶ (ΓK).obj ((HM).obj (op ((ResM).obj X))) := by
  let a : (ResK).obj ((HP).obj (op ((BP).obj X))) ⟶
      (HK).obj (op ((ResK).obj ((BP).obj X))) := (eP).hom.app (op ((BP).obj X))
  let b : (HK).obj (op ((ResK).obj ((BP).obj X))) ⟶
      (HK).obj (op ((BK).obj ((ResM).obj X))) := (HK).map ((eB).inv.app X).op
  let c : (HK).obj (op ((BK).obj ((ResM).obj X))) ⟶
      (ΓK).obj ((HM).obj (op ((ResM).obj X))) := (δK).hom.app (op ((ResM).obj X))
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 500000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Hermitian induction comparison commutes with restriction to the compact
Lie algebra and the canonical Bernstein and Zuckerman restriction isomorphisms. -/
theorem hermitianInductionComparison_compactLie (X : GKModule.{u} Q.ambientPair) :
    hermitianInductionAmbientRestriction (Q := Q) (D := D) (hD := hD) (hDfin := hDfin)
        (S := S) (hS := hS) (hSfin := hSfin) (hC := hC) (hB := hB) (hreal := hreal) X =
      hermitianInductionCompactRestriction (Q := Q) (D := D) (hD := hD) (hDfin := hDfin)
        (S := S) (hS := hS) (hSfin := hSfin) (hC := hC) (hB := hB) (hreal := hreal) X := by
  let Xₖ := (ResM).obj X
  let V := (BP).obj X
  let Vₖ := (BK).obj Xₖ
  let Y := (HP).obj (op V)
  let Yₖ := (HK).obj (op Vₖ)
  let E : (ResM).obj ((HQ).obj (op X)) ⟶ (HM).obj (op Xₖ) := (eQ).hom.app (op X)
  let F : (ResK).obj Y ⟶ Yₖ := (eP).hom.app (op V) ≫ (HK).map ((eB).inv.app X).op
  let g : (restrictCompactFunctor (r)).obj Y ⟶ (HQ).obj (op X) :=
    ((zP).homEquiv Y ((HQ).obj (op X))).symm ((δP).hom.app (op X))
  let gₖ : (restrictCompactFunctor (s)).obj Yₖ ⟶ (HM).obj (op Xₖ) :=
    ((zK).homEquiv Yₖ ((HM).obj (op Xₖ))).symm ((δK).hom.app (op Xₖ))
  let φ : (ResK).obj Y ⟶ (ΓK).obj ((ResM).obj ((HQ).obj (op X))) :=
    (ResK).map ((δP).hom.app (op X)) ≫ (eZ).hom.app ((HQ).obj (op X))
  let ω := ((zK).homEquiv ((ResK).obj Y) ((ResM).obj ((HQ).obj (op X)))).symm
  dsimp only [hermitianInductionAmbientRestriction, hermitianInductionCompactRestriction]
  apply adjunction_square_of_mates (F := restrictCompactFunctor (s)) (G := ΓK)
    (zK)
  apply hom_ext
  apply LinearMap.ext
  intro ξ
  apply restrictedHermitianEvaluation_injective Xₖ (γM) hB (hM)
  apply LinearMap.ext
  intro x
  have hω : linearMap (ω φ) ξ = linearMap g ξ := LinearMap.congr_fun
    (zuckermanLieRestrictionIso_homEquiv_symm P.k (r) (s) rfl hB
      (hP) (hQ) (hp) (hq) (ip) (iq) (dp) (dq) (hK) Y ((HQ).obj (op X))
      ((δP).hom.app (op X))) ξ
  change restrictedHermitianEvaluation Xₖ (γM) hB (hM) (linearMap E (linearMap (ω φ) ξ)) x =
    restrictedHermitianEvaluation Xₖ (γM) hB (hM) (linearMap gₖ (linearMap F ξ)) x
  have hres :
      restrictedHermitianEvaluation Xₖ (γM) hB (hM) (linearMap E (linearMap g ξ)) x =
        restrictedHermitianEvaluation X (γQ) hB (hQ) (linearMap g ξ) x :=
    restrictedHermitianDual_restrictLieNatIso_evaluation (P := Q.ambientPair) (K := MPair)
      (γQ) P.k.incl
      Subtype.val_injective (iq) (hq) P.compactLieConjugation (fun _ ↦ rfl) hB (hQ) (hM)
      X (linearMap g ξ) x
  have hval :
      restrictedHermitianEvaluation X (γQ) hB (hQ) (linearMap g ξ) x =
        restrictedHermitianEvaluation Xₖ (γM) hB (hM) (linearMap gₖ (linearMap F ξ)) x :=
    Q.hermitianInductionComparison_compactLie_evaluation D hD hDfin S hS hSfin hC hB hreal X ξ x
  exact (congrArg (fun y ↦ restrictedHermitianEvaluation Xₖ (γM) hB (hM) (linearMap E y) x) hω).trans
    (hres.trans hval)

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
    (J : ChainComplex (GKModule.{u} Q.ambientPair) ℕ) :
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
    (J : ChainComplex (GKModule.{u} Q.ambientPair) ℕ) :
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
    (HKc).map ((HomologicalComplex.opFunctor (GKModule.{u} (KPair)) (down)).map e.inv.op)
  let c : (HKc).obj U₀.op ⟶ (ZKc).obj ((HMc).obj J₀.op) :=
    (NatIso.mapHomologicalComplex (δK) (up)).hom.app J₀.op
  exact (a ≫ b) ≫ c

set_option maxHeartbeats 500000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Hermitian induction square commutes on the coefficient complexes. -/
theorem hermitianInductionComparison_compactLie_complex
    (J : ChainComplex (GKModule.{u} Q.ambientPair) ℕ) :
    Q.hermitianInductionAmbientRestrictionComplex D hD hDfin S hS hSfin hC hB hreal J =
      Q.hermitianInductionCompactRestrictionComplex D hD hDfin S hS hSfin hC hB hreal J := by
  dsimp only [hermitianInductionAmbientRestrictionComplex,
    hermitianInductionCompactRestrictionComplex]
  exact HomologicalComplex.hom_ext _ _ fun j ↦ by
    dsimp only [Functor.mapHomologicalComplex, Functor.mapHomologicalComplexCompIso,
      NatIso.mapHomologicalComplex, NatTrans.mapHomologicalComplex,
      HomologicalComplex.op, HomologicalComplex.opFunctor, Iso.app,
      HomologicalComplex.comp_f, Quiver.Hom.unop_op]
    simpa only [hermitianInductionAmbientRestriction, hermitianInductionCompactRestriction] using
      Q.hermitianInductionComparison_compactLie D hD hDfin S hS hSfin hC hB hreal (J.X j)

end Complex

section Homology

variable (l : WithConv ((ℂ ⊗[ℝ] A₀) →ₗ[ℂ] ℂ))
  (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : ℂ ⊗[ℝ] A₀) = 1)

local instance : (ResK).PreservesHomology :=
  restrictLie_preservesHomology P.k P.pairCoordinates (KPair) (hP) (hp) (ip) (dp)

local notation "ΓP" => zuckermanFunctor (Q := Q.ambientPair) (hP)
  Q.restriction.toCoalgHom.toLinearMap
local notation "ResKc" => Functor.mapHomologicalComplex (ResK) (up)
local notation "ZKc" => Functor.mapHomologicalComplex (ΓK) (up)
local notation "HKc" => Functor.mapHomologicalComplex (HK) (up)
local notation "O" => HomologicalComplex.opFunctor (GKModule (KPair)) (down)
local notation "UC" => restrictedHermitianDual_homologyIso (γP) hC (hP) l hl h₁
local notation "UK" => restrictedHermitianDual_homologyIso (γK) hC (hK) l hl h₁
local notation "Hmap" => HomologicalComplex.homologyMap

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison on the cochain complexes respects both the dual homology
identification and the exact homology comparison for restriction. -/
theorem hermitianInductionComparison_compactLie_homology
    (J : ChainComplex (GKModule.{u} Q.ambientPair) ℕ) (n : ℕ) :
    let J₀ : ChainComplex (GKModule.{u} (MPair)) ℕ :=
      ((ResM).mapHomologicalComplex (down)).obj J
    let U : ChainComplex (GKModule.{u} P.pairCoordinates) ℕ :=
      ((BP).mapHomologicalComplex (down)).obj J
    let U₀ : ChainComplex (GKModule.{u} (KPair)) ℕ :=
      ((BK).mapHomologicalComplex (down)).obj J₀
    let V : CochainComplex (GKModule.{u} Q.ambientPair) ℕ :=
      ((HQ).mapHomologicalComplex (up)).obj J.op
    let V₀ : CochainComplex (GKModule.{u} (MPair)) ℕ :=
      ((HM).mapHomologicalComplex (up)).obj J₀.op
    let W : CochainComplex (GKModule.{u} P.pairCoordinates) ℕ :=
      ((ΓP).mapHomologicalComplex (up)).obj V
    let g : ((HP).mapHomologicalComplex (up)).obj U.op ⟶ W :=
      (NatIso.mapHomologicalComplex (δP) (up)).hom.app J.op
    let g₀ : (HKc).obj U₀.op ⟶ (ZKc).obj V₀ :=
      (NatIso.mapHomologicalComplex (δK) (up)).hom.app J₀.op
    let b : ((ResK).mapHomologicalComplex (down)).obj U ≅ U₀ :=
      (Functor.mapHomologicalComplexCompIso (eB) (down)).app J
    let z : (ResKc).obj W ⟶
        (ZKc).obj (((ResM).mapHomologicalComplex (up)).obj V) :=
      (Functor.mapHomologicalComplexCompIso (eZ) (up)).hom.app V
    let q : (ResKc).obj (((ΓP).mapHomologicalComplex (up)).obj V) ⟶ (ZKc).obj V₀ := z ≫
      (ZKc).map ((Functor.mapHomologicalComplexCompIso (eQ) (up)).hom.app J.op)
    (ResK).map ((UC U n).hom ≫ Hmap g n) ≫ ((W.sc n).mapHomologyIso (ResK)).inv ≫ Hmap q n =
      (eP).hom.app (op (U.homology n)) ≫
        (HK).map (((U.sc n).mapHomologyIso (ResK)).hom).op ≫
        (HK).map (Hmap b.inv n).op ≫ (UK U₀ n).hom ≫ Hmap g₀ n := by
  intro J₀ U U₀ V V₀ W g g₀ b z q
  let U' := ((ResK).mapHomologicalComplex (down)).obj U
  let C := ((HP).mapHomologicalComplex (up)).obj U.op
  let p := (Functor.mapHomologicalComplexCompIso (eP) (up)).hom.app U.op
  let f := (HKc).map ((O).map b.inv.op)
  have hg : (ResK).map (Hmap g n) ≫ ((W.sc n).mapHomologyIso (ResK)).inv =
      ((C.sc n).mapHomologyIso (ResK)).inv ≫ Hmap ((ResKc).map g) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map g) (ResK)
  have hcoef : (ResKc).map g ≫ q = p ≫ f ≫ g₀ := by
    simpa only [J₀, U, U₀, V, V₀, W, g, g₀, b, z, q, U', C, p, f,
      hermitianInductionAmbientRestrictionComplex,
      hermitianInductionCompactRestrictionComplex, Category.assoc] using
      Q.hermitianInductionComparison_compactLie_complex D hD hDfin S hS hSfin hC hB hreal J
  have hH : Hmap ((ResKc).map g) n ≫ Hmap q n =
      Hmap p n ≫ Hmap f n ≫ Hmap g₀ n :=
    (HomologicalComplex.homologyMap_comp ((ResKc).map g) q n).symm.trans
      ((congrArg (fun a ↦ Hmap a n) hcoef).trans
        ((HomologicalComplex.homologyMap_comp p (f ≫ g₀) n).trans
          (congrArg (Hmap p n ≫ ·) (HomologicalComplex.homologyMap_comp f g₀ n))))
  have hres : (ResK).map (UC U n).hom ≫ ((C.sc n).mapHomologyIso (ResK)).inv ≫ Hmap p n =
      (eP).hom.app (op (U.homology n)) ≫
        (HK).map (((U.sc n).mapHomologyIso (ResK)).hom).op ≫ (UK U' n).hom :=
    restrictedHermitianDual_homologyIso_restriction (γP) hC (hP) l hl h₁
      (γK) (hK) (ResK) (eP) U n
  have hdual : (UK U' n).hom ≫ Hmap f n = (HK).map (Hmap b.inv n).op ≫ (UK U₀ n).hom :=
    (restrictedHermitianDual_homologyIso_naturality (γK) hC (hK) l hl h₁ b.inv n).symm
  have h := HomologyComparison.homology_restriction_paste
    ((ResK).map (UC U n).hom) ((ResK).map (Hmap g n))
    ((W.sc n).mapHomologyIso (ResK)).inv ((C.sc n).mapHomologyIso (ResK)).inv
    (Hmap q n) (Hmap ((ResKc).map g) n) (Hmap p n) (Hmap f n) (Hmap g₀ n)
    ((eP).hom.app (op (U.homology n)))
    ((HK).map (((U.sc n).mapHomologyIso (ResK)).hom).op)
    (UK U' n).hom ((HK).map (Hmap b.inv n).op) (UK U₀ n).hom hg hH hres hdual
  have hmap := congrArg (fun a ↦ a ≫ ((W.sc n).mapHomologyIso (ResK)).inv ≫ Hmap q n)
    ((ResK).map_comp (UC U n).hom (Hmap g n))
  exact hmap.trans ((Category.assoc _ _ _).trans h)

end Homology

end RestrictionSquare

end ClassicalFPP.ProperThetaStableParabolic
