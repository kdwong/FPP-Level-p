import SharedGK.Modules.Basic
import ClassicalFPP.OrdinarySmoothCompactCompatibility
import ClassicalFPP.SectionFourOrdinarySmoothCompactComparison
import ClassicalFPP.SectionFourOrdinarySchemeNormalization
import ClassicalFPP.SectionFourOrdinaryRealTangentSum
import ClassicalFPP.OrdinarySmoothQuotientTransport
import ClassicalFPP.OrdinarySmoothCompactTransport

/-! The normalized Lie action in the smooth compact realization of ordinary induction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff CategoryTheory.MonObj

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 660000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (weight : Fin n → ℤ) (hweight : Antitone weight) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, weight i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry (n := n) s hs hpos weight hweight hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "TC" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs weight
local notation "Areal" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of Areal)
local notation "K" => points ℝ XK ℝ
local notation "ε" => CompactRealPoints.pointHom Areal
local notation "P₀" => originalSymplecticCartanPair n

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

private local instance compactSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ Areal))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))

private local instance : Smooth (XK ↘ Spec (.of ℝ)) := compactSmooth (n := n)
private local instance : TopologicalSpace K := realPointsTopology XK
private local instance : ChartedSpace (Fin (realPointsDimension XK) → ℝ) K := realPointsChartedSpace XK
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)

local notation "Oreal" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "ξ" => complexPointHom Oreal

/-- The compact evaluation equivalence intertwines the ordinary action
with a Lie action satisfying compact covariance, the compact
differential, and the normalized evaluation identity on the actual
real parabolic tangent. The same equivalence transports each prescribed
ordinary quotient, with equality on every original induced vector. -/
theorem centralOrdinary_exists_smoothCompactLieEquiv
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (TC))
    (hJ : (centralOriginalInductionGeometry s hs hpos weight hweight hlen hform).SameCompactRestrictions J)
    (r : centralSplitFunctions s hs)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (F : SplitFlagSmoothScheme r.val) (Z : Representations.{0} J.leviPair)
    (ν : Module.Dual ℂ (G).splitSpace) :
    let N := J.data.outer
    let χ := J.data.outerSplit.character ν
    let iP := centralOrdinarySchemeRealLieEquiv hs hpos weight hweight hlen hform J r hr F
    let κ := centralOrdinarySchemeNormalizedCharacter hs hpos weight hweight hlen hform r F ν
    CartanPair.HasSmoothCompactAction (R := F.RealParabolicLie)
      (P₀) J.leviPair N χ Z chartK i₀ ε ξ
      (originalCompactRealTangent n) (fun Y ↦ (iP Y).val) (fun Y ↦ (iP Y).property)
      (fun Y ↦ deriv (fun t : ℝ ↦ (κ (F.parabolicRealExp (t • Y)) : ℂ)) 0) := by
  intro N χ iP κ
  have h := centralOrdinary_exists_smoothCompactEquiv hs hpos weight hweight hlen hform J hJ Z ν
  have hd (Y : F.RealParabolicLie) :=
    (centralOrdinarySchemeNormalizedCharacter_hasDerivAt
      hs hpos weight hweight hlen hform J r hr F ν Y).deriv
  exact CartanPair.hasSmoothCompactAction_of_picture
    (R := F.RealParabolicLie) (P₀) J.leviPair N χ Z chartK i₀ ε ξ h
    (originalCompactRealTangent n) (fun Y ↦ (iP Y).val) (fun Y ↦ (iP Y).property)
    (fun Y ↦ deriv (fun t : ℝ ↦ (κ (F.parabolicRealExp (t • Y)) : ℂ)) 0)
    hd (fun X ↦ CompactRealPoints.isSmoothLocallyFinite Areal X.coaction)
    (originalCompactRealTangent_action n)

end ClassicalFPP.SectionFour
