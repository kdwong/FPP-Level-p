import ClassicalFPP.HermitianPairingEvaluation
import ClassicalFPP.CohomologicalFormRestriction
import ClassicalFPP.PairHermitianFunctorEvaluation
import ClassicalFPP.HermitianCohomologySign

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
local notation "hcoord" => fun a ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal a)

local notation "δP" => hermitianInductionComparison (r) (hP) (hQ) (γP) hC (γQ) hB
  (fun _ ↦ rfl) (hcoord)
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (r) (hP) (hQ))
  (completedRestrictionDualIso D hD hDfin S hS hSfin (r) (hP) (hQ) hC hB)
local notation "δK" => hermitianInductionComparison (s) (hK) (hM) (γK) hC (γM) hB
  (fun _ ↦ rfl) (hcoord)
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (s) (hK) (hM))
  (completedRestrictionDualIso D hD hDfin S hS hSfin (s) (hK) (hM) hC hB)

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
  bernsteinDerivedFormMap

local notation "FP" => bernsteinDerivedFormMap D hD hDfin S hS hSfin
  (r) (hP) (hQ) (γP) hC (γQ) hB
local notation "FK" => bernsteinDerivedFormMap D hD hDfin S hS hSfin
  (s) (hK) (hM) (γK) hC (γM) hB

include l hl h₁ lB hlB h₁B in
/-- The compact middle-degree form is the pullback of the ambient derived
form on the actual bottom-layer vectors. -/
theorem derivedHermitianInductionPairing_bottomLayer
    (Z : Representations.{u} Q.leviPair)
    (E : (BPD) Q.degree ≅ (ZPD) Q.degree)
    (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree)
    (H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm (γQ))
    (hE : (ResK).map (E.hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z))) ≫
        ((zD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) =
      ((bD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) ≫
        E₀.hom.app ((ResM).obj (Q.oppositeInducedPair (Q.normalizedLevi Z)))) :
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let i : U.asGK ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
    let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
    let f := H.toDualMorphism hB (hQ)
    let f₀ := (Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)
    ∀ v w : (((BKD) Q.degree).obj U.asGK).V,
      restrictedHermitianFunctorEvaluation (((BKD) Q.degree).obj U.asGK)
          γK hC hK (linearMap ((FK) E₀ ((dK) Q.degree) f₀) v) w =
        restrictedHermitianFunctorEvaluation (((BPD) Q.degree).obj I)
          γP hC hP (linearMap ((FP) E ((dP) Q.degree) f) (linearMap m v))
            (linearMap m w) := by
  intro I U i m f f₀ v w
  have h := Q.derivedHermitianInductionFormMap_bottomLayer D hD hDfin S hS hSfin
    hC hB hreal l hl h₁ lB hlB h₁B Z E E₀ H hE
  exact restrictedHermitianFunctorEvaluation_pullback P.k
    (P := P.pairCoordinates) (K := KPair) (hP) (hK) (ip) (hp) hC (γP)
    P.compactLieConjugation (fun _ ↦ rfl) (V := ((BPD) Q.degree).obj I)
    (W := ((BKD) Q.degree).obj U.asGK) m ((FP) E ((dP) Q.degree) f)
    ((FK) E₀ ((dK) Q.degree) f₀) h v w

include l hl h₁ lB hlB h₁B in
/-- Positivity of the signed compact derived pairing passes to the image of
the actual bottom-layer map in left cohomological induction. -/
theorem derivedHermitianInductionPairing_positive_on_bottomLayerImage
    (Z : Representations.{u} Q.leviPair)
    (E : (BPD) Q.degree ≅ (ZPD) Q.degree)
    (E₀ : (BKD) Q.degree ≅ (ZKD) Q.degree)
    (H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm (γQ))
    (hE : (ResK).map (E.hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z))) ≫
        ((zD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) =
      ((bD) Q.degree).hom.app (Q.oppositeInducedPair (Q.normalizedLevi Z)) ≫
        E₀.hom.app ((ResM).obj (Q.oppositeInducedPair (Q.normalizedLevi Z)))) :
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let i : U.asGK ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
    let m := ((BKD) Q.degree).map i ≫ ((bD) Q.degree).inv.app I
    let f := H.toDualMorphism hB (hQ)
    let f₀ := (Q.oppositeInducedCompactHermitianForm hC Z hreal H).toDualMorphism hB (hM)
    let sgn : ℂ := ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
    (∀ v : (((BKD) Q.degree).obj U.asGK).V, v ≠ 0 →
      0 < (sgn •
        restrictedHermitianFunctorEvaluation (((BKD) Q.degree).obj U.asGK)
          γK hC hK (linearMap ((FK) E₀ ((dK) Q.degree) f₀) v) v).re) →
    ∀ y ∈ LinearMap.range (linearMap m), y ≠ 0 →
      0 < (sgn •
        restrictedHermitianFunctorEvaluation (((BPD) Q.degree).obj I)
          γP hC hP (linearMap ((FP) E ((dP) Q.degree) f) y) y).re := by
  intro I U i m f f₀ sgn
  exact positive_on_image_of_pairing_pullback (linearMap m)
    (fun x y ↦ restrictedHermitianFunctorEvaluation (((BPD) Q.degree).obj I)
      γP hC hP (linearMap ((FP) E ((dP) Q.degree) f) x) y)
    (fun v w ↦ restrictedHermitianFunctorEvaluation (((BKD) Q.degree).obj U.asGK)
      γK hC hK (linearMap ((FK) E₀ ((dK) Q.degree) f₀) v) w)
    (Q.derivedHermitianInductionPairing_bottomLayer D hD hDfin S hS hSfin
      hC hB hreal l hl h₁ lB hlB h₁B Z E E₀ H hE) sgn

end Derived

end Homology

end ClassicalFPP.ProperThetaStableParabolic
