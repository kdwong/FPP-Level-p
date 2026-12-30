import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarContinuation

/-! A meromorphic identity on a nonempty open subset extends as an identity
of meromorphic germs throughout the complex plane. -/

open Set Filter
open scoped Topology

namespace ClassicalFPP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two globally meromorphic functions that agree on a nonempty open set
have the same meromorphic germ at every point. -/
theorem meromorphic_eventuallyEq_of_open_agreement
    {f g : ℂ → E} (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (heq : ∀ z ∈ U, f z = g z) :
    ∀ z : ℂ, f =ᶠ[𝓝[≠] z] g := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hlocal : f =ᶠ[𝓝[≠] z₀] g := by
    have hmem₀ : ∀ᶠ z in 𝓝 z₀, z ∈ U := hU.mem_nhds hz₀
    have hmem : ∀ᶠ z in 𝓝[≠] z₀, z ∈ U :=
      hmem₀.filter_mono nhdsWithin_le_nhds
    filter_upwards [hmem] with z hz
    exact heq z hz
  have horder₀ : meromorphicOrderAt (fun z ↦ f z - g z) z₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [hlocal] with z hz
    exact sub_eq_zero.mpr hz
  intro z
  have horder : meromorphicOrderAt (fun z ↦ f z - g z) z = ⊤ := by
    by_contra hne
    have hfinite := (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ z) (mem_univ z₀) hne
    exact hfinite horder₀
  have hzero := meromorphicOrderAt_eq_top_iff.mp horder
  filter_upwards [hzero] with w hw
  exact sub_eq_zero.mp hw

end ClassicalFPP
