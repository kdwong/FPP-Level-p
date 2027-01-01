import SharedGK.Modules.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Continuation of weak matrix coefficients along a complex line.
No value is assigned to the unnormalized integral at a pole. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.OrdinaryInduction

namespace WeakIntegral

theorem continuation {f g : ℂ → ℂ} {a b : ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝 a] g) : f =ᶠ[𝓝[≠] b] g := by
  have hm : MeromorphicOn (f - g) Set.univ := fun z _ ↦ (hf z).sub (hg z)
  have ha : meromorphicOrderAt (f - g) a = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with z hz using sub_eq_zero.mpr hz
  have hb : meromorphicOrderAt (f - g) b = ⊤ := by
    by_contra hb
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ b) (Set.mem_univ a) hb ha
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hb] with z hz using sub_eq_zero.mp hz

theorem at_regular {f g : ℂ → ℂ} {a b : ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝 a] g) (cf : ContinuousAt f b) (cg : ContinuousAt g b) :
    f b = g b :=
  tendsto_nhds_unique_of_eventuallyEq
    (cf.tendsto.mono_left nhdsWithin_le_nhds)
    (cg.tendsto.mono_left nhdsWithin_le_nhds)
    (continuation (b := b) hf hg h)

variable {N : Type*} [MeasurableSpace N]

/-- Two coefficients computed with the same measure, in a common
domain of convergence. The pointwise comparison includes the action
of the inducing map before evaluation by the linear functional. -/
theorem equal_integrals {μ : Measure N} {f g : N → ℂ}
    {v w : ℂ} (hf : v = ∫ n, f n ∂μ) (hg : w = ∫ n, g n ∂μ)
    (h : ∀ n, f n = g n) : v = w :=
  hf.trans ((integral_congr_ae (Eventually.of_forall h)).trans hg.symm)

#print axioms continuation
#print axioms at_regular
#print axioms equal_integrals
end WeakIntegral
end ClassicalFPP.OrdinaryInduction
