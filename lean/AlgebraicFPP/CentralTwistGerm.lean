import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeCentralFactor

noncomputable section

open Filter Topology MeasureTheory Representation Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionThree

variable {Ω M N L H : Type*} [MeasurableSpace Ω]
  [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
  [AddCommGroup L] [Module ℂ L] [AddCommGroup H] [Module ℂ H]

/-- The meromorphic germs agree even before regularity is known. -/
theorem meromorphic_central_twist_germ
    (μ : Measure Ω) (derived : H →ₗ[ℂ] L) (ν ζ z : L →ₗ[ℂ] ℂ)
    (hz : z.comp derived = 0) (a : Ω → L) (ha : ∀ n, a n ∈ derived.range)
    (kernel : ℝ → M → Ω → N) (B : ℂ → ℂ → M →ₗ[ℂ] N)
    (hIntegral : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ u,
      B v s u = ∫ n, Complex.exp ((ν + (s : ℂ) • ζ + v • z) (a n)) • kernel s u n ∂μ)
    (hmero : ∀ v u, MeromorphicOn (fun s ↦ B v s u) Set.univ)
    (v w : ℂ) (u : M) : (fun s ↦ B v s u) =ᶠ[𝓝[≠] w] (fun s ↦ B 0 s u) := by
  have he := meromorphic_eventuallyEq_of_positive_real (hmero v u) (hmero 0 u)
    (fun s hs ↦ by
      rw [hIntegral v s hs u, hIntegral 0 s hs u]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro n
      obtain ⟨y, hy⟩ := ha n
      have hzy : z (a n) = 0 := by
        rw [← hy]
        exact LinearMap.congr_fun hz y
      simp only [LinearMap.add_apply, LinearMap.smul_apply, hzy, smul_zero, add_zero])
  exact he w

end ClassicalFPP.SectionThree
