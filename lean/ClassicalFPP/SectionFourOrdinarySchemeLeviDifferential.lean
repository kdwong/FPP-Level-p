import ClassicalFPP.SectionFourOrdinaryFlagSmoothScheme
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra

/-! The differential of the actual smooth Levi projection in the central datum. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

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

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "C" => centralRealCartanChange s hs

private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

variable {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)
local notation "P" => (S.parabolic : Grp (Over Base))

private local instance : Smooth (P).X.hom := S.parabolic_smooth

private local instance : IsAffine (P).X.left := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  exact isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

/-- The actual Lie-group differential of the Levi projection, composed
with the Levi inclusion, has the prescribed ordinary inducing projection
as its complex defining matrix in the mixed frame. -/
theorem centralOrdinarySchemeLeviProjection_differential
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (F : SplitFlagSmoothScheme x.val) (X : F.RealParabolicLie) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J x hx F X
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let f := F.retraction ≫ F.levi.arrow
    let D := LieGroups.homLieDifferential
      (I := Chart (F.parabolic : Grp (Over Base))) (J := Chart SpG) (realGroupHom f)
    ((realSymplecticDefiningLieEquiv n (D X)).val.map Complex.ofRealHom) =
      (centralRealSplitCoordinates s hs (J.data.outer.parabolicData.projection Z).val).val := by
  intro Y Z f D
  let p (t : ℝ) := F.parabolicRealExp (t • X)
  let q (t : ℝ) := F.originalParabolicRealEquiv hs (p t)
  let E := centralOrdinaryRealParabolicMixedLieEquiv hs hpos mu hmu hlen hform J x hx
  have hY : (F.parabolicRealLieEquiv X).val.val = ((C)⁻¹).val * Y.val.val * (C).val := by
    have h : E Y = F.parabolicRealLieEquiv X := E.apply_symm_apply (F.parabolicRealLieEquiv X)
    rw [← h, centralOrdinaryRealParabolicMixedLieEquiv_apply, centralRealSplitFrameLieEquiv_matrix]
  have hm (t : ℝ) : ((C)⁻¹).val * (q t).val.val * (C).val = (F.parabolicRealEquiv (p t)).val.val := by
    let i := centralRealSplitFlagMixedEquiv hs x.val
    have h := congrArg (fun a : symplecticSplitFlagParabolic x.val ↦ a.val.val)
      (i.apply_symm_apply (F.parabolicRealEquiv (p t)))
    change ((C)⁻¹).val * (q t).val.val * (((C)⁻¹)⁻¹).val = _ at h
    simpa only [inv_inv] using h
  have hq : HasDerivAt (fun t ↦ ((C)⁻¹).val * (q t).val.val * (C).val)
      (((C)⁻¹).val * Y.val.val * (C).val) 0 := by
    have hc : (fun t ↦ ((C)⁻¹).val * (q t).val.val * (C).val) =
        fun t : ℝ ↦ NormedSpace.exp (t • (((C)⁻¹).val * Y.val.val * (C).val)) := by
      funext t
      rw [hm, F.parabolicRealExp_matrix, map_smul]
      change NormedSpace.exp (t • (F.parabolicRealLieEquiv X).val.val) = _
      rw [hY]
    rw [hc]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (((C)⁻¹).val * Y.val.val * (C).val) (0 : ℝ)
  obtain ⟨B, hB, hBC⟩ :=
    centralRealSplitFlagLeviRetraction_diff_ordinary hs hpos mu hmu hlen hform J x hx q 0 Y hq
  have hf (t : ℝ) :
      (centralRealSplitFlagLeviRetraction hs x.val (q t)).val.val =
        NormedSpace.exp (t • (realSymplecticDefiningLieEquiv n (D X)).val) := by
    rw [← F.retraction_original_real_apply hs]
    change (symplecticMatrixPointEquiv ℝ ℝ n
      (realGroupHom F.levi.arrow (realGroupHom F.retraction (p t)))).val = _
    have hh : realGroupHom F.levi.arrow (realGroupHom F.retraction (p t)) = realGroupHom f (p t) := by
      change (p t ≫ F.retraction.hom.hom) ≫ F.levi.arrow.hom.hom = (p t) ≫ f.hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    rw [hh]
    change (symplecticMatrixPointEquiv ℝ ℝ n
      (realGroupHom f (lieGroupExp (I := Chart (F.parabolic : Grp (Over Base))) (t • X)))).val = _
    rw [lieGroupExp_naturality (realGroupHom f) (realGroupHom_smooth f), map_smul,
      realSymplecticDefiningExp_matrix, map_smul]
    rfl
  have hD : HasDerivAt (fun t ↦ (centralRealSplitFlagLeviRetraction hs x.val (q t)).val.val)
      (realSymplecticDefiningLieEquiv n (D X)).val 0 := by
    simp_rw [hf]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (realSymplecticDefiningLieEquiv n (D X)).val (0 : ℝ)
  rw [hD.unique hB]
  exact hBC

end ClassicalFPP.SectionFour
