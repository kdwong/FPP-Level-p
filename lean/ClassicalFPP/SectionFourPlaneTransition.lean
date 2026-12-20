import ClassicalFPP.SectionFourPlaneWeights
import ClassicalFPP.SectionFourPlaneNormalization

/-! The compact-action coefficient on the actual real-plane target component. -/

noncomputable section
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {W E : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  [AddCommGroup E] [Module ℂ E]

def compactTangent (Y : symmetricTracefree) : compactLie :=
  -(Y.val 0 2) • compactRotation 0 2 - (Y.val 1 2) • compactRotation 1 2

def compactCrossCasimir : Module.End ℂ (symmetricTracefree ⊗[ℂ] W) :=
  crossCasimir (sourceRotation 0 1) (sourceRotation 0 2) (sourceRotation 1 2)
    (LieModule.toEnd ℂ compactLie W (compactRotation 0 1))
    (LieModule.toEnd ℂ compactLie W (compactRotation 0 2))
    (LieModule.toEnd ℂ compactLie W (compactRotation 1 2))

theorem tensor_toEnd_rotation (a b : Fin 3) :
    LieModule.toEnd ℂ compactLie (symmetricTracefree ⊗[ℂ] W) (compactRotation a b) =
      diagonalAction (sourceRotation a b)
        (LieModule.toEnd ℂ compactLie W (compactRotation a b)) := by
  apply TensorProduct.ext'
  intro Y w
  change ⁅compactRotation a b, Y ⊗ₜ[ℂ] w⁆ =
    sourceRotation a b Y ⊗ₜ[ℂ] w + Y ⊗ₜ[ℂ] ⁅compactRotation a b, w⁆
  rw [TensorProduct.LieModule.lie_tmul_right, sourceRotation_eq_toEnd]
  rfl

theorem tensor_compactCasimir_eq_diagonal :
    compactCasimir (W := symmetricTracefree ⊗[ℂ] W) =
      orthogonalCasimir
        (diagonalAction (sourceRotation 0 1) (LieModule.toEnd ℂ compactLie W (compactRotation 0 1)))
        (diagonalAction (sourceRotation 0 2) (LieModule.toEnd ℂ compactLie W (compactRotation 0 2)))
        (diagonalAction (sourceRotation 1 2) (LieModule.toEnd ℂ compactLie W (compactRotation 1 2))) := by
  simp only [compactCasimir, tensor_toEnd_rotation]

/-- The compact component of the parabolic decomposition gives the
tensor-Casimir contribution to the inducing-fibre evaluation. -/
theorem compactCrossCasimir_activeEvaluation (φ : W →ₗ[ℂ] E)
    (Y : symmetricTracefree) (w : W) :
    detectionEvaluation φ (compactCrossCasimir (Y ⊗ₜ[ℂ] w)) =
      (2 : ℂ) • φ ⁅compactTangent Y, w⁆ := by
  obtain ⟨h0, h1, h2⟩ := rotationAdjoint_active Y.val
  change activeCoordinate (sourceRotation 0 1 Y) = 0 at h0
  change activeCoordinate (sourceRotation 0 2 Y) = -(Y.val 0 2 + Y.val 2 0) at h1
  change activeCoordinate (sourceRotation 1 2 Y) = -(Y.val 1 2 + Y.val 2 1) at h2
  simp only [compactCrossCasimir, crossCasimir, LinearMap.add_apply, TensorProduct.map_tmul,
    map_add, detectionEvaluation_tmul, h0, h1, h2, zero_smul, zero_add,
    LieModule.toEnd_apply_apply]
  rw [Y.property.1.apply 0 2, Y.property.1.apply 1 2]
  simp only [compactTangent, sub_lie, smul_lie, map_sub, map_smul, smul_sub, smul_smul]
  module

/-- The normalized scalar term and the compact differential, after
the plane-derived contribution has been removed. -/
def normalizedPlaneEvaluation (φ : W →ₗ[ℂ] E) (u : ℂ) :
    symmetricTracefree ⊗[ℂ] W →ₗ[ℂ] E :=
  (u + 3 / 2) • detectionEvaluation φ -
    (1 / 2 : ℂ) • (detectionEvaluation φ).comp compactCrossCasimir

theorem normalizedPlaneEvaluation_tmul (φ : W →ₗ[ℂ] E) (u : ℂ)
    (Y : symmetricTracefree) (w : W) :
    normalizedPlaneEvaluation φ u (Y ⊗ₜ[ℂ] w) =
      ((u + 3 / 2) * Y.val 2 2) • φ w - φ ⁅compactTangent Y, w⁆ := by
  simp only [normalizedPlaneEvaluation, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, detectionEvaluation_tmul, compactCrossCasimir_activeEvaluation,
    smul_smul, activeCoordinate]
  module

variable [LieModule.IsIrreducible ℂ compactLie W]

/-- Both the coefficient and target Casimir scalars are deduced from
their highest weights. -/
theorem targetSubmodule_crossCasimir (φ : W →ₗ[ℂ] E) {k : ℂ} (hk : k ≠ 0)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * k)) (hv : φ v ≠ 0) :
    (compactCrossCasimir (W := W)).comp (targetSubmodule k v).incl.toLinearMap =
      (2 - k) • (targetSubmodule k v).incl.toLinearMap := by
  unfold compactCrossCasimir
  refine tensorCasimir_eigenvalue_of_compactCasimirs (W := W) (T := targetSubmodule k v)
    (LieModule.toEnd ℂ compactLie W (compactRotation 0 1))
    (LieModule.toEnd ℂ compactLie W (compactRotation 0 2))
    (LieModule.toEnd ℂ compactLie W (compactRotation 1 2)) k
    (compactCasimir_eq_degree k v P) (targetSubmodule k v).incl.toLinearMap ?_
  apply LinearMap.ext
  intro w
  change orthogonalCasimir _ _ _ w.val = ((k + 1) * (k + 2)) • w.val
  rw [← tensor_compactCasimir_eq_diagonal]
  exact targetSubmodule_compactCasimir φ hk v P hv w.val w.property

/-- The coefficient `(k+1)/2` on the actual detected target component. -/
theorem normalizedPlaneEvaluation_on_target (φ : W →ₗ[ℂ] E) {k : ℂ} (hk : k ≠ 0)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * k)) (hv : φ v ≠ 0) (u : ℂ) :
    (normalizedPlaneEvaluation φ u).comp (targetSubmodule k v).incl.toLinearMap =
      (u + (k + 1) / 2) • (detectionEvaluation φ).comp (targetSubmodule k v).incl.toLinearMap := by
  have hc := targetSubmodule_crossCasimir φ hk v P hv
  apply LinearMap.ext
  intro w
  have he := LinearMap.congr_fun hc w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at he
  simp only [normalizedPlaneEvaluation, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, he, map_smul]
  module

theorem normalizedPlaneEvaluation_nonzero_on_target (φ : W →ₗ[ℂ] E) {k : ℂ} (hk : k ≠ 0)
    (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * k)) (hv : φ v ≠ 0)
    (u : ℂ) (hu : u + (k + 1) / 2 ≠ 0) :
    ∃ w ∈ targetSubmodule k v, normalizedPlaneEvaluation φ u w ≠ 0 := by
  obtain ⟨w, hw, hφw⟩ := targetSubmodule_evaluation_ne_zero φ hk v hv
  refine ⟨w, hw, ?_⟩
  have he := LinearMap.congr_fun (normalizedPlaneEvaluation_on_target φ hk v P hv u) ⟨w, hw⟩
  change normalizedPlaneEvaluation φ u w = (u + (k + 1) / 2) • detectionEvaluation φ w at he
  rw [he]
  exact smul_ne_zero hu hφw

end ClassicalFPP.SectionFour.RealPlane
