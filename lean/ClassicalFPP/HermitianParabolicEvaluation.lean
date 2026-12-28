import ClassicalFPP.HermitianRestrictionGenerators
import ClassicalFPP.HermitianFormRestriction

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

section RestrictionOfPairs

open TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (H : LieSubalgebra ℂ g)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hK : EnvelopingCoaction.PreservesBracket P₀.adjoint)
  (hM : EnvelopingCoaction.PreservesBracket Q₀.adjoint)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (dp : letI := P.adjoint
    ∀ (Y : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C Y) x = ⁅P.inclusion Y, x⁆)
  (hconj : ∀ (p : WithConv (C →ₐ[ℂ] ℂ)) (Y : AlgebraicGroupLieAlgebra ℂ C),
    atPoint p.ofConv P.adjoint (P.inclusion Y) = P.inclusion (conjugateTangent p Y))
  (γP : PairConjugation P) (γQ : PairConjugation Q)
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hcoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
  (hcoord₀ : ∀ c, s.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (s.coordinate c))
  (χ : H ≃ₛₗ[starRingEnd ℂ] H)
  (hχ : ∀ x, H.incl (χ x) = γP.lie (H.incl x))
  (hχ₀ : ∀ x, H.incl (χ x) = γQ.lie (H.incl x))

local notation "γK" => γP.restrictLie H.incl Subtype.val_injective ip hp χ hχ
local notation "γM" => γQ.restrictLie H.incl Subtype.val_injective iq hq χ hχ₀
local notation "ResK" => restrictLieFunctor H.incl ip hp
local notation "ResM" => restrictLieFunctor H.incl iq hq
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "HK" => restrictedHermitianDualFunctor (γK) hC hK
local notation "HM" => restrictedHermitianDualFunctor (γM) hB hM
local notation "BP" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "BK" => bernsteinFunctor D hD hDfin S hS hSfin s hK hM
local notation "zP" => restrictCompactZuckermanAdjunction r hP
local notation "zK" => restrictCompactZuckermanAdjunction s hK

local notation "δP" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hcoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)
local notation "δK" => hermitianInductionComparison s hK hM (γK) hC (γM) hB
  (fun _ ↦ rfl) hcoord₀
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin s hK hM)
  (completedRestrictionDualIso D hD hDfin S hS hSfin s hK hM hC hB)
local notation "eP" => restrictedHermitianDual_restrictLieNatIso γP H.incl
  Subtype.val_injective ip hp χ hχ hC hP hK
local notation "eB" => bernsteinLieRestrictionIso D hD hDfin S hS hSfin H s
  hP hK hM hp hq ip iq hC dp hconj r hQ hrs

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the two evaluations on the same inducing vector after
restriction. The transport F is the dual of the Bernstein comparison. -/
abbrev CompatibleGeneratorEquation
    (X : Representations.{u} Q) (ξ : ((HP).obj (op ((BP).obj X))).V) (x : X.V) : Prop :=
    let Xₖ := (ResM).obj X
    let V := (BP).obj X
    let Vₖ := (BK).obj Xₖ
    let F := (eP).hom.app (op V) ≫ (HK).map ((eB).inv.app X).op
    let g := ((zP).homEquiv ((HP).obj (op V)) ((HQ).obj (op X))).symm ((δP).hom.app (op X))
    let gₖ := ((zK).homEquiv ((HK).obj (op Vₖ)) ((HM).obj (op Xₖ))).symm ((δK).hom.app (op Xₖ))
    restrictedHermitianEvaluation X (γQ) hB (hQ) (linearMap g ξ) x =
      restrictedHermitianEvaluation Xₖ (γM) hB (hM) (linearMap gₖ (linearMap F ξ)) x

private theorem compatibleGeneratorEquation_holds
    (X : Representations.{u} Q) (ξ : ((HP).obj (op ((BP).obj X))).V) (x : X.V) :
    CompatibleGeneratorEquation D hD hDfin S hS hSfin H r s hrs hP hQ hK hM
      hp hq ip iq hC hB dp hconj γP γQ hLie hcoord hcoord₀ χ hχ hχ₀ X ξ x :=
  comparison_of_compatible_generators D hD hDfin S hS hSfin H r s hrs hP hQ hK hM
    hp hq ip iq hC hB dp hconj γP γQ hLie hcoord hcoord₀ χ hχ hχ₀ X ξ x

end RestrictionOfPairs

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
local notation "HP" => restrictedHermitianDualFunctor (γP) hC (hP)
local notation "BP" => bernsteinFunctor D hD hDfin S hS hSfin (r) (hP) (hQ)
local notation "hcoord" => fun a ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal a)

local notation "hconj" => P.pairCoordinates.inclusion_conjugateTangent (hP) (dp)
  (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤))

set_option maxHeartbeats 750000 in
set_option maxRecDepth 6000 in
/-- The ordinary Hermitian comparisons have the same evaluation after compact
Lie restriction and transport of a compact inducing generator. -/
theorem hermitianInductionComparison_compactLie_evaluation
    (X : Representations.{u} Q.ambientPair) (ξ : ((HP).obj (op ((BP).obj X))).V) (x : X.V) :
    CompatibleGeneratorEquation D hD hDfin S hS hSfin P.k
      (P := P.pairCoordinates) (Q := Q.ambientPair) (P₀ := KPair) (Q₀ := MPair)
      (r) (s) rfl (hP) (hQ) (hK) (hM) (hp) (hq) (ip) (iq) hC hB (dp) (hconj)
      (γP) (γQ) (fun _ ↦ rfl) (hcoord) (hcoord) P.compactLieConjugation
      (fun _ ↦ rfl) (fun _ ↦ rfl) X ξ x :=
  compatibleGeneratorEquation_holds D hD hDfin S hS hSfin P.k
    (P := P.pairCoordinates) (Q := Q.ambientPair) (P₀ := KPair) (Q₀ := MPair)
    (r) (s) rfl (hP) (hQ) (hK) (hM) (hp) (hq) (ip) (iq) hC hB (dp) (hconj)
    (γP) (γQ) (fun _ ↦ rfl) (hcoord) (hcoord) P.compactLieConjugation
    (fun _ ↦ rfl) (fun _ ↦ rfl) X ξ x

end ClassicalFPP.ProperThetaStableParabolic
