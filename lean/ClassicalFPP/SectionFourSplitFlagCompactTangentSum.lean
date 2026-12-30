import ClassicalFPP.SectionFourOriginalCompactSchemeDifferential
import ClassicalFPP.SectionFourTrivialParabolicComparison

/-! The actual symplectic compact and parabolic inclusion differentials. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "K" => originalSymplecticCompactScheme n
local notation "P" => (S.parabolic : Grp (Over Base))

private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
private local instance : Smooth (K).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ (compactSymplecticCoordinateAlgebra n))))
  exact (HasRingHomProperty.Spec_iff («P» := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
private local instance : Smooth (P).X.hom := S.parabolic_smooth
private local instance : IsAffine (P).X.left := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  exact isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

/-- The inclusion differentials of the actual flag parabolic and the
original compact group span the ambient real Lie algebra. -/
theorem SplitFlagSmoothScheme.realParabolicCompactTangent_sum :
    Function.Surjective
      ((LieGroups.homLieDifferential (I := Chart P) (J := Chart SpG)
          (realGroupHom S.parabolic.arrow)).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := Chart K) (J := Chart SpG)
          (realGroupHom (originalSymplecticCompactInclusion n))).toLinearMap) := by
  intro X
  let E := realSymplecticDefiningLieEquiv n
  obtain ⟨⟨Y, Z⟩, h⟩ := lemma47Split_real_tangent_coprod_surjective c (E X)
  let Y₀ := S.parabolicRealLieEquiv.symm Y
  refine ⟨⟨Y₀, Z⟩, E.injective ?_⟩
  rw [LinearMap.coprod_apply, map_add]
  change E (LieGroups.homLieDifferential (I := Chart P) (J := Chart SpG)
      (realGroupHom S.parabolic.arrow) Y₀) +
    E (LieGroups.homLieDifferential (I := Chart K) (J := Chart SpG)
      (realGroupHom (originalSymplecticCompactInclusion n)) Z) = _
  rw [← S.parabolicRealLieEquiv_apply, originalSymplecticCompactInclusion_differential,
    S.parabolicRealLieEquiv.apply_symm_apply]
  exact h

end ClassicalFPP.SectionFour
