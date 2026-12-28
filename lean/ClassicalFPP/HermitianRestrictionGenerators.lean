import ClassicalFPP.HermitianGeneratorEvaluation
import ClassicalFPP.CompactLieHermitianConjugation
import ClassicalFPP.CompactBernsteinComparison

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
  (dq : letI := Q.adjoint
    ∀ (Y : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B Y) x = ⁅Q.inclusion Y, x⁆)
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
local notation "ΓK" => zuckermanFunctor (Q := Q₀) hK s.coordinate.toCoalgHom.toLinearMap

local notation "δP" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hcoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)
local notation "δK" => hermitianInductionComparison s hK hM (γK) hC (γM) hB
  (fun _ ↦ rfl) hcoord₀
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin s hK hM)
  (completedRestrictionDualIso D hD hDfin S hS hSfin s hK hM hC hB)
local notation "eP" => restrictedHermitianDual_restrictLieNatIso γP H.incl
  Subtype.val_injective ip hp χ hχ hC hP hK
local notation "eQ" => restrictedHermitianDual_restrictLieNatIso γQ H.incl
  Subtype.val_injective iq hq χ hχ₀ hB hQ hM
local notation "eZ" => zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hK
local notation "eB" => bernsteinLieRestrictionIso D hD hDfin S hS hSfin H s
  hP hK hM hp hq ip iq hC dp hconj r hQ hrs

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 6000 in
/-- The ordinary Hermitian comparisons have the same evaluation after compact
Lie restriction and transport of a compact inducing generator. -/
theorem comparison_of_compatible_generators
    (X : Representations.{u} Q) (ξ : ((HP).obj (op ((BP).obj X))).V) (x : X.V) :
    let Xₖ := (ResM).obj X
    let V := (BP).obj X
    let Vₖ := (BK).obj Xₖ
    let F := (eP).hom.app (op V) ≫ (HK).map ((eB).inv.app X).op
    let g := ((zP).homEquiv ((HP).obj (op V)) ((HQ).obj (op X))).symm ((δP).hom.app (op X))
    let gₖ := ((zK).homEquiv ((HK).obj (op Vₖ)) ((HM).obj (op Xₖ))).symm ((δK).hom.app (op Xₖ))
    restrictedHermitianEvaluation X (γQ) hB (hQ) (linearMap g ξ) x =
      restrictedHermitianEvaluation Xₖ (γM) hB (hM) (linearMap gₖ (linearMap F ξ)) x := by
  intro Xₖ V Vₖ F g gₖ
  let e := (eB).inv.app X
  let p := (eP).hom.app (op V)
  let q := (HK).map e.op
  let v (t : Finset ι) (x : X.V) := bernsteinTmul D hD hDfin S hS hSfin (r) (hP) (hQ) X
    (PairHecke.compactInclusion D hD hDfin P (hP) (CompactHecke.localUnit D hD t)) x
  let w (t : Finset ι) (x : Xₖ.V) := bernsteinTmul D hD hDfin S hS hSfin (s) (hK) (hM) Xₖ
    (PairHecke.compactInclusion D hD hDfin P₀ (hK) (CompactHecke.localUnit D hD t)) x
  have hv (t : Finset ι) (x : X.V) : linearMap e (w t x) = v t x :=
    bernsteinLieRestrictionIso_inv_compactGenerator D hD hDfin S hS hSfin H (s)
      (hP) (hK) (hM) (hp) (hq) (ip) (iq) X hC (dp) (hconj) (r) (hQ) hrs
      (CompactHecke.localUnit D hD t) x
  have hp' := restrictedHermitianDual_restrictLieNatIso_evaluation (γP) H.incl
    Subtype.val_injective (ip) (hp) χ hχ hC (hP) (hK) V
  have hq' := restrictedHermitianDualFunctor_evaluation (γK) hC (hK) e
  have hG := ordinary_comparison_on_generators D hD hDfin S hS hSfin
    (r) (hP) (hQ) (γP) hC (γQ) hB hLie hcoord X
  have hKval := ordinary_comparison_on_generators D hD hDfin S hS hSfin
    (s) (hK) (hM) (γK) hC (γM) hB (fun _ ↦ rfl) hcoord₀ Xₖ
  exact equal_values_of_inducing_generators (linearMap g) (linearMap gₖ)
    (restrictedHermitianEvaluation X (γQ) hB (hQ))
    (restrictedHermitianEvaluation Xₖ (γM) hB (hM))
    (restrictedHermitianEvaluation V (γP) hC (hP))
    (restrictedHermitianEvaluation ((ResK).obj V) (γK) hC (hK))
    (restrictedHermitianEvaluation Vₖ (γK) hC (hK))
    v w (linearMap e) (linearMap p) (linearMap q) (linearMap F)
    (linearMap_comp p q) hp' hq' hv hG hKval ξ x

end RestrictionOfPairs

end ClassicalFPP.ProperThetaStableParabolic
