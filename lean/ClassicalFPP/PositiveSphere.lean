import SharedGK.Modules.Basic
import ClassicalFPP.PositiveEigenvector
import ClassicalFPP.PositiveForms
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Real bilinear forms evaluated on the unit sphere. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Diagonal evaluation, regarded as a linear form in the bilinear
form being evaluated. -/
def diagonal (x : V) : Module.Dual ℝ (LinearMap.BilinForm ℝ V) where
  toFun B := B x x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonal_continuous [FiniteDimensional ℝ V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    {Y : Type*} [TopologicalSpace Y] {v : Y → V} (hv : Continuous v) :
    Continuous fun q : Y × F ↦ diagonal (v q.1) (f q.2) := by
  let c : Module.Dual ℝ V →ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap.toLinearMap
  let b : LinearMap.BilinForm ℝ V →ₗ[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
    { toFun := fun B ↦ LinearMap.toContinuousLinearMap (c.comp B)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bf : F →ₗ[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) := b.comp f
  have hbf : Continuous (bf : F → (V →L[ℝ] V →L[ℝ] ℝ)) :=
    LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := F)
      (F' := V →L[ℝ] V →L[ℝ] ℝ) bf
  have hb : Continuous fun q : Y × F ↦ bf q.2 := hbf.comp continuous_snd
  have hx : Continuous fun q : Y × F ↦ v q.1 := hv.comp continuous_fst
  exact (hb.clm_apply hx).clm_apply hx

theorem on_sphere {x : V} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem sphere_nonnegative {B : LinearMap.BilinForm ℝ V}
    (hb : ∀ x : ↥(sphere (0 : V) 1), 0 ≤ diagonal x.val B) :
    ∀ v : V, 0 ≤ B v v := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have h := hb ⟨_,on_sphere hx⟩
  change 0 ≤ B (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) at h
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hp) hp

end ClassicalFPP.PositiveResolvent
