import SharedGK.Modules.Basic
import AlgebraicFPP.RegularProductLimit

noncomputable section

open Filter Topology
set_option autoImplicit false
set_option Elab.async false
namespace ClassicalFPP.SectionThree

variable {M N H : Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [AddCommGroup H] [Module ℂ H]

/-- On a fixed compact multiplicity space the internal factor at a
singular parameter is determined by its germ. An injective complementary
factor at one value of the deformation suffices for this assertion. -/
theorem common_meromorphic_factor {ι : Type*} (i₀ : ι)
    (A : ι → M →ₗ[ℂ] H) (B : ι → ℂ → M →ₗ[ℂ] N) (C : ι → N →ₗ[ℂ] H) (z : ℂ)
    (h : ∀ i, RegularMultiplicityProduct z (A i) (B i) (C i))
    (hi : Function.Injective (C i₀))
    (hm : ∀ u, MeromorphicAt (fun s ↦ B i₀ s u) z)
    (he : ∀ i u, (fun s ↦ B i s u) =ᶠ[𝓝[≠] z] (fun s ↦ B i₀ s u)) :
    ∃ L : M →ₗ[ℂ] N, ∀ i, A i = (C i).comp L := by
  obtain ⟨L,_,hL⟩ := (h i₀).remove_poles hi hm
  refine ⟨L,fun i ↦ LinearMap.ext fun u ↦ ?_⟩
  exact (h i).at_limit ((hL u).congr' (he i u).symm)

/-- The same assertion with a separate compact realization of each source. -/
theorem common_meromorphic_factor_of_equiv {ι : Type*} (i₀ : ι)
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (R : ∀ i, U i ≃ₗ[ℂ] M) (A : ∀ i, U i →ₗ[ℂ] H)
    (B : ι → ℂ → M →ₗ[ℂ] N) (C : ι → N →ₗ[ℂ] H) (z : ℂ)
    (h : ∀ i, RegularMultiplicityProduct z ((A i).comp (R i).symm.toLinearMap) (B i) (C i))
    (hi : Function.Injective (C i₀))
    (hm : ∀ u, MeromorphicAt (fun s ↦ B i₀ s u) z)
    (he : ∀ i u, (fun s ↦ B i s u) =ᶠ[𝓝[≠] z] (fun s ↦ B i₀ s u)) :
    ∃ L : M →ₗ[ℂ] N, ∀ i, A i = (C i).comp (L.comp (R i).toLinearMap) := by
  obtain ⟨L,hL⟩ := common_meromorphic_factor i₀
    (fun i ↦ (A i).comp (R i).symm.toLinearMap) B C z h hi hm he
  refine ⟨L, fun i ↦ LinearMap.ext fun u ↦ ?_⟩
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    LinearMap.congr_fun (hL i) (R i u)

end ClassicalFPP.SectionThree
