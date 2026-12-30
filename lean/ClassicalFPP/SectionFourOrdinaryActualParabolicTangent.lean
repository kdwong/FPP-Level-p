import ClassicalFPP.SectionFourOrdinaryActualCompactIntersection

/-! The differential of the original real parabolic inclusion. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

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
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n
local notation "c₀" => centralRealCartanChange s hs
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G₀" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification
private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n

variable {r : centralSplitFunctions s hs} (F : SplitFlagSmoothScheme r.val)
local notation "PG" => (F.parabolic : Grp (Over Base))

private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left

/-- The differential of the original parabolic inclusion is the prescribed
ordinary parabolic tangent in the original defining coordinates. -/
theorem SplitFlagSmoothScheme.originalRealParabolicInclusion_differential
    (J : OrdinaryInduction.SRV.InductionGeometry (G₀) (O) (T))
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Y : F.RealParabolicLie) :
    realSymplecticDefiningLieEquiv n
      (LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG)
        (F.originalRealParabolicInclusion hs) Y) =
      (centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F Y).val := by
  let p := realGroupHom F.parabolic.arrow
  let c : pt ⟶ (SpG).X := (E).symm c₀
  let q := (MulAut.conj c).toMonoidHom
  have hp : ContMDiff (Chart PG) (Chart SpG) ∞ p := realGroupHom_smooth F.parabolic.arrow
  have hq : ContMDiff (Chart SpG) (Chart SpG) ∞ q := by
    change ContMDiff (Chart SpG) (Chart SpG) ∞ (fun a : pt ⟶ (SpG).X ↦ c * a * c⁻¹)
    exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  let D := LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG) p
  have hd := LieGroups.homLieDifferential_comp (I := Chart PG) (J := Chart SpG) (L := Chart SpG)
    p q hp hq
  let y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F Y
  let M := centralOrdinaryRealParabolicMixedLieEquiv hs hpos mu hmu hlen hform J r hr
  have hy : (F.parabolicRealLieEquiv Y).val.val = (c₀⁻¹).val * y.val.val * (c₀).val := by
    have h : M y = F.parabolicRealLieEquiv Y := M.apply_symm_apply (F.parabolicRealLieEquiv Y)
    rw [← h, centralOrdinaryRealParabolicMixedLieEquiv_apply, centralRealSplitFrameLieEquiv_matrix]
  have hc : (E) c = c₀ := (E).apply_symm_apply _
  have hci : (E) c⁻¹ = c₀⁻¹ := (map_inv (E) c).trans (congrArg Inv.inv hc)
  have hOne : ((c₀).val * (c₀⁻¹).val) = 1 := congrArg Subtype.val (mul_inv_cancel c₀)
  apply Subtype.ext
  rw [F.originalRealParabolicInclusion_eq_conj hs]
  change (realSymplecticDefiningLieEquiv n (LieGroups.homLieDifferential
    (I := Chart PG) (J := Chart SpG) (q.comp p) Y)).val = y.val.val
  rw [hd]
  change (realSymplecticDefiningLieEquiv n (LieGroups.lieAdjoint (I := Chart SpG) c (D Y))).val = y.val.val
  rw [realSymplecticDefiningLieEquiv_adjoint, hc, hci, ← F.parabolicRealLieEquiv_apply, hy]
  simp only [Matrix.mul_assoc, hOne, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hOne, Matrix.one_mul]

end ClassicalFPP.SectionFour
