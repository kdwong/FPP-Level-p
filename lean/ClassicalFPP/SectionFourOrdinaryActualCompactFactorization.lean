import ClassicalFPP.SectionFourOrdinaryActualCompactIntersection

/-! Smooth product factorizations for the prescribed original flag. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n s : ℕ} (hs : 2 * s ≤ n)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n
local notation "c₀" => centralRealCartanChange s hs
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)

variable {x : Fin n → ℝ} (S : SplitFlagSmoothScheme x)
local notation "PG" => (S.parabolic : Grp (Over Base))
local notation "p₀" => S.originalRealParabolicInclusion hs

private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
private local instance : Smooth (KG).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ (compactSymplecticCoordinateAlgebra n))))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
private local instance : Smooth (PG).X.hom := S.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  exact isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

theorem SplitFlagSmoothScheme.originalRealParabolicInclusion_smooth :
    ContMDiff (Chart PG) (Chart SpG) ∞ p₀ := by
  rw [S.originalRealParabolicInclusion_eq_conj hs]
  let b : pt ⟶ (SpG).X := (E).symm c₀
  let p := realGroupHom S.parabolic.arrow
  have hp : ContMDiff (Chart PG) (Chart SpG) ∞ p := realGroupHom_smooth S.parabolic.arrow
  change ContMDiff (Chart PG) (Chart SpG) ∞ (fun a : pt ⟶ (PG).X ↦ b * p a * b⁻¹)
  exact (contMDiff_const.mul hp).mul contMDiff_const

/-- The inclusion of the actual real flag parabolic is a closed embedding. -/
theorem SplitFlagSmoothScheme.originalRealParabolicInclusion_isClosedEmbedding :
    Topology.IsClosedEmbedding p₀ := by
  rw [S.originalRealParabolicInclusion_eq_conj hs]
  letI : IsTopologicalGroup (pt ⟶ (SpG).X) :=
    realPoints_isTopologicalGroup (G := (SpG).X.left)
  let a : pt ⟶ (SpG).X := (E).symm c₀
  let e : (pt ⟶ (SpG).X) ≃ₜ (pt ⟶ (SpG).X) :=
    (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
  letI : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  let q : (PG).X.left.asOver Base ⟶ (SpG).X.left.asOver Base := S.parabolic.arrow.hom.hom
  have hf : Topology.IsClosedEmbedding (realGroupHom S.parabolic.arrow) :=
    isClosedEmbedding_realPoints_closedImmersion
      (G := (SpG).X.left) (H := (PG).X.left) q
  change Topology.IsClosedEmbedding
    (fun z : pt ⟶ (PG).X ↦ a * realGroupHom S.parabolic.arrow z * a⁻¹)
  exact e.isClosedEmbedding.comp hf

/-- The local product factorizations in the signed defining basis transfer
to the prescribed original flag parabolic. -/
theorem SplitFlagSmoothScheme.originalRealParabolicCompact_localFactorization :
    LieGroups.Manifold.HasContMDiffLocalSections ((Chart PG).prod (Chart KG)) (Chart SpG) ∞
      (fun u : (pt ⟶ (PG).X) × (pt ⟶ (KG).X) ↦ p₀ u.1 * k₀ u.2) := by
  let b : pt ⟶ (SpG).X := (E).symm c₀
  have hb : b ∈ (k₀).range := by
    apply (originalSymplecticCompactInclusion_range_iff n b).mpr
    rw [show (E) b = c₀ from (E).apply_symm_apply _]
    exact centralRealCartanChange_orthogonal s hs
  obtain ⟨v, hv⟩ := hb
  intro g
  let p := realGroupHom S.parabolic.arrow
  let t (w : pt ⟶ (SpG).X) := b⁻¹ * w
  have ht : ContMDiff (Chart SpG) (Chart SpG) ∞ t := contMDiff_mul_left
  obtain ⟨f, hf, he⟩ := S.realParabolicCompact_localFactorization (t g)
  let m (u : (pt ⟶ (PG).X) × (pt ⟶ (KG).X)) := (u.1, v * u.2)
  have hm : ContMDiff ((Chart PG).prod (Chart KG)) ((Chart PG).prod (Chart KG)) ∞ m :=
    contMDiff_fst.prodMk (contMDiff_mul_left.comp contMDiff_snd)
  refine ⟨m ∘ f ∘ t, (hm.contMDiffAt (x := f (t g))).comp g (hf.comp g ht.contMDiffAt), ?_⟩
  have hh := he.comp_tendsto (ht.continuous.continuousAt (x := g))
  filter_upwards [hh] with w hw
  change p (f (t w)).1 * k₀ (f (t w)).2 = b⁻¹ * w at hw
  change p₀ (f (t w)).1 * k₀ (v * (f (t w)).2) = w
  rw [S.originalRealParabolicInclusion_eq_conj hs]
  change MulAut.conj b (p (f (t w)).1) * k₀ (v * (f (t w)).2) = w
  rw [MulAut.conj_apply, map_mul, hv, mul_assoc (b * _), inv_mul_cancel_left, mul_assoc, hw,
    mul_inv_cancel_left]

end ClassicalFPP.SectionFour
