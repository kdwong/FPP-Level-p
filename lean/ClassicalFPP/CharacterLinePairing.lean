import ClassicalFPP.IsotypicProjection
import SharedGK.Modules.Basic

/-! A compact character occurring with multiplicity one determines the
restriction of any invariant sesquilinear pairing to that character in
the first variable. -/
noncomputable section
open Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

variable {K F V : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] [AddCommGroup V] [Module ℂ V]
  (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
  [IsIrreducible τ] [IsSemisimpleRepresentation ρ]

/-- A single projection onto the character line works simultaneously
for both forms. Neither form has to be Hermitian. -/
theorem proportional_on_character
    (hτ : Module.finrank ℂ F = 1) (hm : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (p : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < (p x x).re)
    (hpinv : ∀ k x y, p (τ k x) (τ k y) = p x y)
    (j : τ.IntertwiningMap ρ) (z : F)
    (b f : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ k x y, b (ρ k x) (ρ k y) = b x y)
    (hf : ∀ k x y, f (ρ k x) (ρ k y) = f x y)
    (hn : ∃ w, f (j z) w ≠ 0) :
    ∃ c : ℂ, ∀ y, b (j z) y = c * f (j z) y := by
  obtain ⟨w,hw⟩ := hn
  have hu : j z ≠ 0 := by
    intro h
    exact hw (by rw [h,map_zero,LinearMap.zero_apply])
  have hj : j ≠ 0 := fun he ↦ hu (by rw [he]; rfl)
  have hz : z ≠ 0 := fun he ↦ hu (by rw [he,map_zero])
  obtain ⟨q,hq,hself⟩ := exists_sesquilinear_isotypic_projection τ ρ p hp hpos hpinv
  have hu' : j z ∈ isotypic τ ρ := ⟨j ⊗ₜ[ℂ] z,rfl⟩
  have hfix : (q (j z) : V) = j z := congrArg Subtype.val (hq ⟨j z,hu'⟩)
  have hc (y : V) : ∃ a : ℂ, (q y : V) = a • j z := by
    have hy : (q y : V) ∈ isotypic τ ρ := (q y).property
    rw [isotypic_eq_range_of_multiplicity_one τ ρ j hj hm] at hy
    obtain ⟨x,hx⟩ := hy
    obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hτ x
    exact ⟨a,hx.symm.trans (map_smul j a z)⟩
  have hr (a : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
      (ha : ∀ k x y, a (ρ k x) (ρ k y) = a x y) (y : V) :
      a (j z) y = a (j z) (q y) := by
    simpa only [hfix] using hself a ha (j z) y
  have hne : f (j z) (j z) ≠ 0 := by
    obtain ⟨a,ha⟩ := hc w
    intro h
    exact hw (by rw [hr f hf w,ha,map_smul,h,smul_zero])
  refine ⟨b (j z) (j z) / f (j z) (j z),fun y ↦ ?_⟩
  obtain ⟨a,ha⟩ := hc y
  rw [hr b hb y,hr f hf y,ha,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    mul_left_comm,div_mul_cancel₀ _ hne]

end ClassicalFPP
