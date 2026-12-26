import ClassicalFPP.TemperedSelection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarContinuation

noncomputable section

open Representation Langlands.RealCoveringGroups Set
open scoped Topology

namespace ClassicalFPP.SectionThree

/-- The summand selected by multiplicity one is fixed whenever the compact
multiplicity spaces are identified with those for a fixed parameter. -/
theorem selected_tempered_index_fixed
    {K U I T : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [Fintype I] [DecidableEq I] {V : T → I → Type*}
    [∀ t i, AddCommGroup (V t i)] [∀ t i, Module ℂ (V t i)]
    (τ : Representation ℂ K U) (ρ : ∀ t i, Representation ℂ K (V t i))
    (t₀ : T) [∀ i, FiniteDimensional ℂ (τ.IntertwiningMap (ρ t₀ i))]
    (hm : Module.finrank ℂ (τ.IntertwiningMap (Representation.directSum (ρ t₀))) = 1)
    (E : ∀ t i, (τ.IntertwiningMap (ρ t i)) ≃ₗ[ℂ] (τ.IntertwiningMap (ρ t₀ i))) :
    ∃! i, ∀ t, Occurs τ (ρ t i) := by
  obtain ⟨i, hi, hu⟩ := existsUnique_tempered_summand_of_multiplicity_one τ (ρ t₀) hm
  have he (t : T) (j : I) : Occurs τ (ρ t j) ↔ Occurs τ (ρ t₀ j) := by
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨E t j f, fun hz ↦ hf ((E t j).injective (hz.trans (map_zero _).symm))⟩
    · rintro ⟨f, hf⟩
      exact ⟨(E t j).symm f, fun hz ↦ hf ((E t j).symm.injective (hz.trans (map_zero _).symm))⟩
  exact ⟨i, fun t ↦ (he t i).mpr hi, fun j hj ↦ hu j (hj t₀)⟩

/-- Naturality on a convergence half-line extends to every regular value.
This supplies restriction of the meromorphic parabolic operators to the
fixed selected summand in Lemma 3.10. -/
theorem meromorphic_naturality_at_regular
    {U V Z W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (i : U →ₗ[ℂ] V) (j : Z →ₗ[ℂ] W)
    (A : ℂ → V →ₗ[ℂ] W) (B : ℂ → U →ₗ[ℂ] Z)
    (hA : ∀ u, MeromorphicOn (fun z ↦ A z (i u)) univ)
    (hB : ∀ u, MeromorphicOn (fun z ↦ j (B z u)) univ)
    (hnat : ∀ (s : ℝ), 0 < s → ∀ u, A s (i u) = j (B s u))
    (z : ℂ) (u : U)
    (hrA : ContinuousAt (fun w ↦ A w (i u)) z)
    (hrB : ContinuousAt (fun w ↦ j (B w u)) z) :
    A z (i u) = j (B z u) := by
  have he := meromorphic_eventuallyEq_of_positive_real (hA u) (hB u)
    (fun s hs ↦ hnat s hs u)
  exact tendsto_nhds_unique_of_eventuallyEq
    (hrA.tendsto.mono_left nhdsWithin_le_nhds)
    (hrB.tendsto.mono_left nhdsWithin_le_nhds) (he z)

end ClassicalFPP.SectionThree
