import ClassicalFPP.SectionFourOriginalCompactSchemeInclusion
import ClassicalFPP.SectionFourOriginalCompactTangentComparison
import ClassicalFPP.SectionFourOriginalRealCompactAdjoint

/-! The analytic tangent of the original compact subgroup scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Scheme WithConv TauCeti
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable (n : ℕ)

local notation "H" => GeneralLinear.coordinateHopfAlgebra ℝ (n + n)
local notation "SpIdeal" => bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ n)
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "SpG" => symplecticGroupScheme ℝ n

local notation "K" => originalSymplecticCompactScheme n

private local instance compactCoordinateSmooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A₀))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n)

private local instance : Smooth (K).X.hom := compactCoordinateSmooth n

private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n

set_option maxHeartbeats 600000 in
private theorem definingTangent_entry
    (Y : GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)) (i j : Fin n ⊕ Fin n) :
    ∃ a : Γ((SpG).X.left, ⊤),
      (∀ z : pt ⟶ (SpG).X, realPointsEvaluation (SpG).X.left z a =
        (symplecticMatrixPointEquiv ℝ ℝ n z).val i j) ∧
      (realSymplecticDefiningLieEquiv n Y).val i j =
        mvfderiv (Chart SpG) (fun z : pt ⟶ (SpG).X ↦ realPointsEvaluation (SpG).X.left z a) 1 Y := by
  obtain ⟨a, ha⟩ := exists_evaluation_generalLinearPointHom_entry (SpG).X.left (n + n)
    (bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)) (finSumFinEquiv i) (finSumFinEquiv j)
  refine ⟨a, fun z ↦ (ha ℝ z).trans (symplecticDefiningPoint_entry z i j), ?_⟩
  let q := (realPointTangent (SpG).X.left (1 : pt ⟶ (SpG).X) Y).val
  have he : (realSymplecticDefiningLieEquiv n Y).val i j =
      ((symplecticMatrixPointEquiv ℝ (DualNumber ℝ) n q).val i j).snd := rfl
  have hq : pointAlgHom (SpG).X.left q a = (symplecticMatrixPointEquiv ℝ (DualNumber ℝ) n q).val i j :=
    (ha (DualNumber ℝ) q).trans (symplecticDefiningPoint_entry q i j)
  exact he.trans ((congrArg TrivSqZeroExt.snd hq).symm.trans
    (congrArg TrivSqZeroExt.snd (pointAlgHom_realTangent_coordinates (SpG).X.left Y a)))

set_option maxHeartbeats 900000 in
/-- The analytic differential of the inclusion of the original compact
scheme agrees with the real compact tangent of the algebraic Cartan pair. -/
theorem originalSymplecticCompactInclusion_differential
    (Y : GroupLieAlgebra (Chart K) (pt ⟶ (K).X)) :
    realSymplecticDefiningLieEquiv n
      (LieGroups.homLieDifferential (I := Chart K) (J := Chart SpG)
        (realGroupHom (originalSymplecticCompactInclusion n)) Y) = originalCompactRealTangent n Y := by
  let u := realGroupHom (originalSymplecticCompactInclusion n)
  let D := LieGroups.homLieDifferential (I := Chart K) (J := Chart SpG) u
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  obtain ⟨a, ha, hD⟩ := definingTangent_entry n (D Y) i j
  let b := compactSymplecticGenericMatrix n i j
  let e := (Scheme.ΓSpecIso (.of A₀)).inv b
  let f : (pt ⟶ (SpG).X) → ℝ := fun z ↦ realPointsEvaluation (SpG).X.left z a
  let g : (pt ⟶ (K).X) → ℝ := fun z ↦ realPointsEvaluation (K).X.left z e
  have hfg : f ∘ u = g := by
    funext z
    have hval := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ M i j)
      (originalSymplecticCompactInclusion_matrix n z)
    exact (ha (u z)).trans (hval.trans
      (spec_coordinate_eq_evaluation A₀ z b))
  have hf := (contMDiff_realPointsEvaluation (SpG).X.left a).mdifferentiableAt
    (x := (1 : pt ⟶ (SpG).X)) (by simp)
  have hu := (realGroupHom_smooth (originalSymplecticCompactInclusion n)).mdifferentiableAt
    (x := (1 : pt ⟶ (K).X)) (by simp)
  have hc : mvfderiv (Chart K) (f ∘ u) 1 Y = mvfderiv (Chart SpG) f 1 (D Y) :=
    mfderiv_comp_apply_of_eq (1 : pt ⟶ (K).X) hf hu u.map_one Y
  have hb : (originalCompactRealTangent n Y).val i j =
      realPointTangentLieEquiv (K).X.left Y e := by
    rw [originalCompactRealTangent_entry]
    change (CompactRealPoints.pointHomTangentFunctional A₀ Y ((1 : ℂ) ⊗ₜ[ℝ] b)).re = _
    rw [CompactRealPoints.pointHomTangentFunctional_tmul, one_mul, Complex.ofReal_re]
    rfl
  calc
    _ = mvfderiv (Chart SpG) f 1 (D Y) := hD
    _ = mvfderiv (Chart K) g 1 Y :=
      hc.symm.trans (congrArg (fun F ↦ mvfderiv (Chart K) F 1 Y) hfg)
    _ = _ := (realPointTangentLieEquiv_apply (K).X.left Y e).symm.trans hb.symm

end ClassicalFPP.SectionFour
