import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSymplecticHaarPairing
import ClassicalFPP.SectionFourZeroPrincipalCompactRealization
import ClassicalFPP.SectionFourZeroPrincipalHaarTrace
import ClassicalFPP.SectionFourSplitFlagCompactTangentSum

/-! The compact Haar pairing of the actual line-only ordinary family. -/

noncomputable section

-- Retain shared dependent types in the parameterized compact actions.
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory MeasureTheory Scheme WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace ClassicalFPP.SectionFour

open scoped SymplecticHaar

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2
attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)

private local instance signCoordinateHopf : HopfAlgebra ℂ (ZeroSignCoordinateAlgebra n) :=
  inferInstance

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "K" => (pt ⟶ Grp.X KG)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P₀" => originalSymplecticCartanPair n
local notation "N" => originalZeroFinePrincipalData n
local notation "κ" => CompactRealPoints.pointHom (compactSymplecticCoordinateAlgebra n)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => zeroSignCompactRealInclusion n

variable [MeasurableSpace (specOver ℝ ℝ ⟶ (originalSymplecticCompactScheme n).X)]
  [BorelSpace (specOver ℝ ℝ ⟶ (originalSymplecticCompactScheme n).X)]
  [MeasurableMul (specOver ℝ ℝ ⟶ (originalSymplecticCompactScheme n).X)]

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option maxHeartbeats 450000 in
set_option diagnostics true in
set_option backward.isDefEq.respectTransparency.types true in
set_option backward.isDefEq.respectTransparency true in
/-- For the prescribed minimal principal series, the actual modules at
opposite real parameters have the invariant normalized compact Haar
pairing and the corresponding positive compact reference form. -/
theorem zeroPrincipal_exists_oppositeHaarPairing
    (Z : Representations.{0} (zeroSignCartanPair n)) (ν : Module.Dual ℂ (Fin n → ℂ))
    (hν : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0)
    («μ» : Measure K) [IsFiniteMeasure «μ»] [Measure.IsOpenPosMeasure «μ»]
    [Measure.IsMulLeftInvariant «μ»] [Measure.IsMulRightInvariant «μ»]
    (B₀ : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hs₀ : B₀.IsSymm) (hp₀ : ∀ v ≠ 0, 0 < (B₀ v v).re) :
    let X_neg := (N).principal Z (-ν)
    let X_pos := (N).principal Z ν
    let π_neg := (pointRepresentation X_neg.coaction).comp κ
    let π_pos := (pointRepresentation X_pos.coaction).comp κ
    let ev (splitParameter : Module.Dual ℂ (Fin n → ℂ)) := (N).induction.parameterEvaluation
      (P₀).preservesBracket ((N).split.character splitParameter) Z
    ∃ (B : X_neg.V →ₗ⋆[ℂ] X_pos.V →ₗ[ℂ] ℂ) (H : X_pos.V →ₗ⋆[ℂ] X_pos.V →ₗ[ℂ] ℂ) (E : Representation.Equiv π_pos π_neg),
      (∀ v w, B v w = ∫ k, B₀ (ev (-ν) (π_neg k v)) (ev ν (π_pos k w)) ∂ «μ») ∧
      B.SeparatingLeft ∧ (∀ k v w, B (π_neg k v) (π_pos k w) = B v w) ∧
      (∀ (Y : spR) v w,
        B (X_neg.action (1 ⊗ₜ[ℝ] Y) v) w + B v (X_pos.action (1 ⊗ₜ[ℝ] Y) w) = 0) ∧
      H.IsSymm ∧ (∀ v ≠ 0, 0 < (H v v).re) ∧
      (∀ k v w, H (π_pos k v) (π_pos k w) = H v w) ∧
      (∀ v, ev (-ν) (E v) = ev ν v) ∧ ∀ v w, B (E v) w = H v w := by
  intro X_neg X_pos π_neg π_pos ev
  let c := zeroPrincipalSplitGrading n
  let F := Classical.choice (exists_splitFlagSmoothScheme c)
  let PG : Grp (Over Base) := F.parabolic
  letI : Smooth PG.X.hom := F.parabolic_smooth
  letI : IsAffine PG.X.left := by
    letI : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
    exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left
  let p₀ := realGroupHom F.parabolic.arrow
  let hp := realGroupHom_smooth F.parabolic.arrow
  let hk := realGroupHom_smooth (originalSymplecticCompactInclusion n)
  let a := LieGroups.homLieHom p₀ hp
  let u := LieGroups.homLieHom k₀ hk
  let M := realSymplecticDefiningLieEquiv n
  let iP := F.parabolicRealLieEquiv
  have ha (Y : F.RealParabolicLie) : M (a Y) = (iP Y).val :=
    (F.parabolicRealLieEquiv_apply Y).symm
  have hai : Function.Injective a := by
    intro Y Z h
    apply iP.injective
    exact Subtype.ext ((ha Y).symm.trans ((congrArg M h).trans (ha Z)))
  have hspan : a.toLinearMap.range ⊔ u.toLinearMap.range = ⊤ := by
    rw [← LinearMap.range_coprod]
    exact LinearMap.range_eq_top.mpr F.realParabolicCompactTangent_sum
  let σ := pointRepresentation Z.coaction
  let X (Y : F.RealParabolicLie) := zeroPrincipalRealParabolicTangent n (iP Y)
  let D (splitParameter : Module.Dual ℂ (Fin n → ℂ)) (Y : F.RealParabolicLie) : Module.End ℂ Z.V :=
    Z.action ((N).induction.parabolicData.projection (X Y)) +
      ((N).induction.halfDensity.differential (X Y) +
        ((N).split.character splitParameter).differential (X Y)) • LinearMap.id
  refine symplectic_oppositeHaarPairing_of_evaluation (n := n)
    (EP := Fin (realPointsDimension PG.X.left) → ℝ)
    p₀ hp hai hspan i₀ σ ((N).principal Z) ev ν «μ» B₀ hs₀ hp₀ D ?_ ?_
    (zeroPrincipal_exists_compactRealization n Z)
  · intro Y v w
    have h := zeroPrincipal_inducingDifferentials_mixed_trace n Z ν hν (iP Y) B₀ v w
    rw [← LieAlgebra.conj_ad_apply iP Y, LinearMap.trace_conj'] at h
    exact h
  · intro t Y v
    have hl := congrArg (fun T : spR ↦ ev t (((N).principal Z t).action (1 ⊗ₜ[ℝ] T) v)) (ha Y)
    exact hl.trans ((N).induction.parameterEvaluation_action (P₀).preservesBracket
      ((N).split.character t) Z (X Y) v)

end ClassicalFPP.SectionFour
