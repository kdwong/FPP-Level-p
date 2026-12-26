import ClassicalFPP.CompactTransition

/-! Normalization on a multiplicity-one lowest type. The argument
continues both directions on the type itself, even at a singular
parameter of the operator on a larger space. -/

noncomputable section
open Langlands.RealCoveringGroups Set Filter
open scoped Topology
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

variable {F V W : Type*} [AddCommGroup F] [Module ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The restriction to the indicated copy of the lowest type is
normalized by its embedding at positive regular parameters. -/
structure Lowest (A : ℂ → V →ₗ[ℂ] W) (i : F →ₗ[ℂ] V) (j : F →ₗ[ℂ] W) : Prop where
  meromorphic : ∀ v, MeromorphicOn (fun z ↦ A z (i v)) univ
  normalization : ∀ s : ℝ, 0 < s → (A s).comp i = j

namespace Lowest
variable {A : ℂ → V →ₗ[ℂ] W} {i : F →ₗ[ℂ] V} {j : F →ₗ[ℂ] W}
  (h : Lowest A i j)
include h

theorem continuation (v : F) (z : ℂ) :
    (fun w ↦ A w (i v)) =ᶠ[𝓝[≠] z] (fun _ ↦ j v) :=
  meromorphic_eventuallyEq_of_positive_real (h.meromorphic v) (MeromorphicOn.const (j v))
    (fun s hs ↦ LinearMap.congr_fun (h.normalization s hs) v) z

/-- Every singularity of the restriction is removable. -/
theorem limit (v : F) (z : ℂ) : Tendsto (fun w ↦ A w (i v)) (𝓝[≠] z) (𝓝 (j v)) :=
  tendsto_const_nhds.congr' (h.continuation v z).symm

theorem regular {z : ℂ} (hc : ∀ v, ContinuousAt (fun w ↦ A w (i v)) z) : (A z).comp i = j := by
  ext v
  exact tendsto_nhds_unique ((hc v).tendsto.mono_left nhdsWithin_le_nhds) (h.limit v z)

/-- At every parameter, the continued restrictions in the two orders
are mutually inverse. This includes a simultaneous equality of exponents. -/
theorem inverse {B : ℂ → W →ₗ[ℂ] V} (hb : Lowest B j i) (z : ℂ) (v : F) :
    Tendsto (fun w ↦ B (-w) (A w (i v))) (𝓝[≠] z) (𝓝 (i v)) ∧
    Tendsto (fun w ↦ A w (B (-w) (j v))) (𝓝[≠] z) (𝓝 (j v)) := by
  have hn : Tendsto (fun w : ℂ ↦ -w) (𝓝[≠] z) (𝓝[≠] (-z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto z).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (show -w ≠ -z from fun he ↦ hw (neg_injective he))⟩
  have h₁ := h.continuation v z
  have h₂ := (hb.continuation v (-z)).comp_tendsto hn
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [h₁, h₂] with w hw hw'
    change B (-w) (j v) = i v at hw'
    exact (congrArg (B (-w)) hw |>.trans hw').symm
  apply tendsto_const_nhds.congr'
  filter_upwards [h₁, h₂] with w hw hw'
  change B (-w) (j v) = i v at hw'
  exact (congrArg (A w) hw' |>.trans hw).symm

end Lowest
end ClassicalFPP.SectionSeven
