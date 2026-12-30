import SharedGK.Modules.Basic
import AlgebraicFPP.CommonMeromorphicFactor
import AlgebraicFPP.CentralTwistGerm

noncomputable section

open Filter Topology
set_option autoImplicit false
set_option Elab.async false
namespace ClassicalFPP.SectionThree

variable {M N H : Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [AddCommGroup H] [Module ℂ H]

open MeasureTheory
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)

/-- For a central deformation, regularity of the full standard operator
and injectivity of the complementary operator at the initial parameter
give the same internal factor for every point on the ray. -/
theorem common_factor_of_central_deformation
    {Ω D D' : Type*} [MeasurableSpace Ω] [CompleteSpace N]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D']
    {U : Ray → Type*} [∀ t, AddCommGroup (U t)] [∀ t, Module ℂ (U t)]
    (R : ∀ t, U t ≃ₗ[ℂ] M) (A : ∀ t, U t →ₗ[ℂ] H)
    (ν : Measure Ω) (derived : D' →ₗ[ℂ] D) (parameter ζ direction : D →ₗ[ℂ] ℂ)
    (hcentral : direction.comp derived = 0) (split : Ω → D) (hsplit : ∀ n, split n ∈ derived.range)
    (kernel : ℝ → M → Ω → N) (B : ℂ → ℂ → M →ₗ[ℂ] N)
    (hBI : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ u,
      B v s u = ∫ n, Complex.exp ((parameter + (s : ℂ) • ζ + v • direction) (split n)) •
        kernel s u n ∂ν)
    (hBm : ∀ v u, MeromorphicOn (fun s ↦ B v s u) Set.univ)
    (z : ℂ) (C : Ray → N →ₗ[ℂ] H)
    (h : ∀ t, RegularMultiplicityProduct z ((A t).comp (R t).symm.toLinearMap)
      (B (t.val : ℂ)) (C t))
    (hi : Function.Injective (C zeroRay)) :
    ∃ L : M →ₗ[ℂ] N, ∀ t, A t = (C t).comp (L.comp (R t).toLinearMap) := by
  refine common_meromorphic_factor_of_equiv zeroRay R A (fun t ↦ B (t.val : ℂ))
    C z h hi (fun u ↦ hBm _ u z (Set.mem_univ _)) ?_
  intro t u
  simpa only [Complex.ofReal_zero] using
    meromorphic_central_twist_germ ν derived parameter ζ direction hcentral split hsplit kernel
      B hBI hBm (t.val : ℂ) z u

end ClassicalFPP.SectionThree
