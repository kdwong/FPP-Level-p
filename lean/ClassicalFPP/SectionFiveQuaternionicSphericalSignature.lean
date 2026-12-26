import ClassicalFPP.SectionFiveQuaternionicSphericalIntertwiner

/-! The spherical normalized pairing on constants and the first compact orbit span. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable (m : ℕ)
local notation "E" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "κ" => ((m : ℝ) + 3 / 2)

def endQuaternionSphericalLp : C(S, ℂ) →L[ℂ] Lp ℂ 2 (endSphereMeasure E) :=
  ContinuousMap.toLp 2 (endSphereMeasure E) ℂ

theorem endQuaternionSphericalLp_injective : Function.Injective (endQuaternionSphericalLp m) :=
  ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2) (μ := endSphereMeasure E)

theorem endQuaternionSphericalLp_const_norm (w : ℂ) :
    ‖endQuaternionSphericalLp m (ContinuousMap.const S w)‖ = ‖w‖ := by
  change ‖Lp.const 2 (endSphereMeasure E) w‖ = ‖w‖
  simpa [measureReal_def] using
    (Lp.norm_const (p := 2) (μ := endSphereMeasure E) (c := w) (by norm_num))

theorem endQuaternionSphericalCoordinate_firstSpace :
    endQuaternionSphericalCoordinate 0 ∈ endQuaternionSphericalFirstSpace m := by
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  simp

theorem endQuaternionSphericalCoordinate_ne_zero :
    endQuaternionSphericalCoordinate (d := m + 1) 0 ≠ 0 := by
  intro h
  let ζ : S := ⟨EuclideanSpace.single (0, 0) 1, by simp⟩
  simpa [ζ, endQuaternion_single] using congrArg (fun f : C(S, ℂ) ↦ f ζ) h

variable (x : ℝ)
variable (J : (endQuaternionSphericalRepresentation (d := m + 1) x).IntertwiningMap
  (endQuaternionSphericalRepresentation (-x)))

theorem endQuaternionSphericalIntertwiner_constant
    (h0 : J (ContinuousMap.const S 1) = ContinuousMap.const S 1) (w : ℂ) :
    J (ContinuousMap.const S w) = ContinuousMap.const S w := by
  have hc : ContinuousMap.const S w = w • ContinuousMap.const S 1 := by
    apply ContinuousMap.ext
    intro ζ
    simp
  calc
    _ = J (w • ContinuousMap.const S 1) := by rw [hc]
    _ = w • ContinuousMap.const S 1 := by rw [map_smul, h0]
    _ = _ := hc.symm

theorem endQuaternionSphericalIntertwiner_constant_pairing
    (h0 : J (ContinuousMap.const S 1) = ContinuousMap.const S 1) (w : ℂ) :
    ⟪endQuaternionSphericalLp m (ContinuousMap.const S w),
      endQuaternionSphericalLp m (J (ContinuousMap.const S w))⟫_ℝ = ‖w‖ ^ 2 := by
  rw [endQuaternionSphericalIntertwiner_constant m x J h0, real_inner_self_eq_norm_sq,
    endQuaternionSphericalLp_const_norm]

theorem endQuaternionSphericalIntertwiner_firstSpace_pairing (hJ : Continuous J)
    (h0 : J (ContinuousMap.const S 1) = ContinuousMap.const S 1) (hx : x + κ ≠ 0)
    {f : C(S, ℂ)} (hf : f ∈ endQuaternionSphericalFirstSpace m) :
    ⟪endQuaternionSphericalLp m f, endQuaternionSphericalLp m (J f)⟫_ℝ =
      ((κ - x) / (κ + x)) * ‖endQuaternionSphericalLp m f‖ ^ 2 := by
  rw [endQuaternionSphericalIntertwiner_firstSpace_scalar m x J hJ h0 hx hf,
    ContinuousLinearMap.map_smul_of_tower, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem endQuaternionSphericalIntertwiner_firstSpace_negative (hJ : Continuous J)
    (h0 : J (ContinuousMap.const S 1) = ContinuousMap.const S 1) (hx : κ < x)
    {f : C(S, ℂ)} (hf : f ∈ endQuaternionSphericalFirstSpace m) (hf0 : f ≠ 0) :
    ⟪endQuaternionSphericalLp m f, endQuaternionSphericalLp m (J f)⟫_ℝ < 0 := by
  have hk : 0 ≤ κ := by positivity
  have hx0 : x + κ ≠ 0 := by linarith
  rw [endQuaternionSphericalIntertwiner_firstSpace_pairing m x J hJ h0 hx0 hf]
  have hv : endQuaternionSphericalLp m f ≠ 0 := by
    intro h
    apply hf0
    apply endQuaternionSphericalLp_injective m
    simpa only [map_zero] using h
  exact mul_neg_of_neg_of_pos (end_scalar hk hx).1 (sq_pos_of_pos (norm_pos_iff.mpr hv))

end ClassicalFPP.SectionFive
