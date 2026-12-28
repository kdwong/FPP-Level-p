import ClassicalFPP.BernsteinZuckermanAmbientComparison
import ClassicalFPP.BottomLayerPairingEvaluation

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
  bernsteinFunctor zuckermanFunctor
  bernsteinDerivedFormMap

local notation "FP" => bernsteinDerivedFormMap D hD hDfin S hS hSfin
  (r) (hP) (hQ) (γP) hC (γQ) hB
local notation "FK" => bernsteinDerivedFormMap D hD hDfin S hS hSfin
  (s) (hK) (hM) (γK) hC (γM) hB

variable (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "Wk" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed determinant-normalized compact comparison admits one ambient
comparison, compatible on every coefficient, which gives the bottom-layer
pullback identity for all inducing modules and invariant Hermitian forms. -/
theorem exists_leftBottomLayer_pairing_of_compactComparison
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (Wk)) (Wk)) ≃ₗ[ℂ] ℂ)
    (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree)
    (hE₀ : ∀ (V₀ : Representations.{u} (MPair)) (T : Representations.{u} (KPair))
      [FiniteDimensional ℂ T.V] (f : T ⟶ ((BKD) Q.degree).obj V₀),
      f ≫ E₀.hom.app V₀ =
        (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ T V₀ ε).hom f) :
    ∃ E : (BPD) Q.degree ≅ (ZPD) Q.degree,
      (∀ X : Representations.{u} Q.ambientPair,
        (ResK).map (E.hom.app X) ≫ ((zD) Q.degree).hom.app X =
          ((bD) Q.degree).hom.app X ≫ E₀.hom.app ((ResM).obj X)) ∧
      ∀ (Z : Representations.{u} Q.leviPair)
        (H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm (γQ)),
      let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
      let U := Q.oppositeInducedCompactSubmodule hC Z
      let i : U.asGK ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
      let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
      (FK) E₀ ((dK) Q.degree)
          ((Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)) =
        m ≫ (ResK).map ((FP) E ((dP) Q.degree) (H.toDualMorphism hB (hQ))) ≫
          (eP).hom.app (op (((BPD) Q.degree).obj I)) ≫ (HK).map m.op := by
  obtain ⟨E, hE⟩ := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  have hlB' : lB = CompactHecke.localUnit S hS {j₀} := by
    simpa only [h₁B, one_smul] using CompactHecke.leftIntegral_eq S hS j₀ hj₀ lB hlB
  have hR (X : Representations.{u} Q.ambientPair) :
      (ResK).map (E.hom.app X) ≫ ((zD) Q.degree).hom.app X =
        ((bD) Q.degree).hom.app X ≫ E₀.hom.app ((ResM).obj X) := by
    subst lB
    exact (congrArg (· ≫ ((zD) Q.degree).hom.app X) (hE X)).trans
      (Q.bernsteinZuckermanMiddle_compactCoefficient_restriction D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ ε E₀ hE₀ X).symm
  refine ⟨E, hR, ?_⟩
  intro Z H
  exact Q.derivedHermitianInductionFormMap_bottomLayer D hD hDfin S hS hSfin
    hC hB hreal l hl h₁ lB hlB h₁B Z E E₀ H (hR _)

include i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 1200000 in
/-- With the same determinant normalization, the compact bottom-layer morphism
to the Hermitian dual is the pullback of the morphism on left cohomological
induction. Invertibility of the parabolic comparison is not assumed. -/
theorem exists_leftBottomLayer_pairing
    (Z : Representations.{u} Q.leviPair)
    (H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm (γQ))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (Wk)) (Wk)) ≃ₗ[ℂ] ℂ) :
    ∃ (E : (BPD) Q.degree ≅ (ZPD) Q.degree) (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree),
      let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
      let U := Q.oppositeInducedCompactSubmodule hC Z
      let i : U.asGK ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
      let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
      (FK) E₀ ((dK) Q.degree)
          ((Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)) =
        m ≫ (ResK).map ((FP) E ((dP) Q.degree) (H.toDualMorphism hB (hQ))) ≫
          (eP).hom.app (op (((BPD) Q.degree).obj I)) ≫ (HK).map m.op := by
  obtain ⟨E₀, hE₀⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E, _, hpull⟩ := Q.exists_leftBottomLayer_pairing_of_compactComparison
    D hD hDfin S hS hSfin hC hB hreal l hl h₁ lB hlB h₁B i₀ h₀ j₀ hj₀ ε E₀ hE₀
  exact ⟨E, E₀, hpull Z H⟩

end Derived

end Homology

end ClassicalFPP.ProperThetaStableParabolic
