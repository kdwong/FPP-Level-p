import SharedGK.Modules.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Abel

/-! Composition at a constant function in the uniform norm. -/

noncomputable section
open Filter Asymptotics
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

theorem continuousMap_comp_constant_hasDerivAt
    {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} {A : E →L[ℝ] F} (hf : HasFDerivAt f A a)
    {q : ℝ → C(X, E)} {q' : C(X, E)} {g : ℝ → C(X, F)}
    (hq : HasDerivAt q q' 0) (h0 : q 0 = ContinuousMap.const X a)
    (hg : ∀ t ξ, g t ξ = f (q t ξ)) :
    HasDerivAt g ((ContinuousLinearMap.compLeftContinuous ℝ X A) q') 0 := by
  let L := ContinuousLinearMap.compLeftContinuous ℝ X A
  have hg0 : g 0 = ContinuousMap.const X (f a) := by
    apply ContinuousMap.ext
    intro ξ
    rw [hg, h0]
    rfl
  have hr : (fun t ↦ g t - ContinuousMap.const X (f a) - L (q t - ContinuousMap.const X a))
      =o[𝓝 0] (fun t ↦ q t - ContinuousMap.const X a) := by
    apply IsLittleO.of_bound
    intro c hc
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hc)
    have ht : Tendsto q (𝓝 0) (𝓝 (ContinuousMap.const X a)) := by
      simpa only [ContinuousAt, h0] using hq.continuousAt
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hδ)] with t ht
    have ht' : ‖q t - ContinuousMap.const X a‖ < δ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using ht
    apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
    intro ξ
    change ‖g t ξ - f a - A (q t ξ - a)‖ ≤ c * ‖q t - ContinuousMap.const X a‖
    rw [hg]
    have hv := (q t - ContinuousMap.const X a).norm_coe_le_norm ξ
    calc
      _ ≤ c * ‖q t ξ - a‖ := hb (by
        simpa only [dist_eq_norm, ContinuousMap.sub_apply,
          ContinuousMap.const_apply] using hv.trans_lt ht')
      _ ≤ c * ‖q t - ContinuousMap.const X a‖ := mul_le_mul_of_nonneg_left hv hc.le
  have hR := hr.trans_isBigO (by simpa only [h0, sub_zero] using hq.isBigO_sub)
  have hL := (L.isBigO_comp (fun t ↦ q t - q 0 - t • q') (𝓝 0)).trans_isLittleO
    (by simpa only [sub_zero] using hq.isLittleO)
  have he : (fun t ↦ (g t - ContinuousMap.const X (f a) - L (q t - ContinuousMap.const X a)) +
      L (q t - q 0 - t • q')) = (fun t ↦ g t - g 0 - t • L q') := by
    funext t
    simp only [h0, hg0, map_sub, map_smul]
    abel
  apply HasDerivAt.of_isLittleO
  have h := hR.add hL
  rw [he] at h
  simpa only [sub_zero] using h

end ClassicalFPP.SectionFive
