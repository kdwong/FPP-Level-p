import ClassicalFPP.SectionEightAreaIntertwiners

/-! Centralizer intertwiners for the character twist of an exterior square. -/
noncomputable section
open Matrix Representation
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {r δ : ℕ} {K F W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ K F} {σ : Representation ℂ K W}
  (hδ : δ ≤ 1) (ρ : K → Matrix (Index r δ) (Index r δ) ℂ)
  (hρ : ∀ U, U ∈ Set.range ρ ↔ Uᴴ * U = 1 ∧ Centralizes U)
  (χ : K → ℂ) (e : F ≃ₗ[ℂ] alternating (Index r δ)) (b : W ≃ₗ[ℂ] ℂ)
  (he : ∀ k v, e (τ k v) = χ k • wedge (ρ k) (e v))
  (hb : ∀ k w, b (σ k w) = χ k * b w)
local notation "I" => Index r δ

include hδ hρ he hb in
/-- Both occurrences of the same character cancel on restriction. -/
theorem equivariant_iff_area (hχ : ∀ k, χ k ≠ 0) (f : F →ₗ[ℂ] W) :
    (∀ k v, f (τ k v) = σ k (f v)) ↔
      ∃! y, ∀ v, b (f v) = areaDual δ y (e v) := by
  let d := b.toLinearMap.comp (f.comp e.symm.toLinearMap)
  have hd (v : F) : d (e v) = b (f v) := by simp [d]
  constructor
  · intro hf
    have hi (k : K) (X : alternating I) : d (wedge (ρ k) X) = d X := by
      obtain ⟨v,rfl⟩ := e.surjective X
      apply mul_left_cancel₀ (hχ k)
      change χ k • d _ = χ k * d _
      rw [← map_smul,← he,hd,hd,hf,hb]
    obtain ⟨y,hy,_⟩ := (centralizer_dual_iff hδ ρ hρ d).mp hi
    have hy' : d = areaDual δ y := hy
    refine ⟨y,fun v ↦ (hd v).symm.trans (DFunLike.congr_fun hy' _),?_⟩
    intro z hz
    apply areaDual_injective r δ
    apply LinearMap.ext
    intro X
    obtain ⟨v,rfl⟩ := e.surjective X
    rw [← hz,← hy',hd]
  rintro ⟨y,hy,_⟩ k v
  apply b.injective
  rw [hb,hy,hy,he,map_smul,smul_eq_mul,invariant_areaDual hδ ρ hρ]

/-- The $r$ coefficients of the area forms parametrize all maps to the
inducing character, also when $K$ is a covering group. -/
def twistedEquiv (hδ : δ ≤ 1) (ρ : K → Matrix I I ℂ)
    (hρ : ∀ U, U ∈ Set.range ρ ↔ Uᴴ * U = 1 ∧ Centralizes U)
    (χ : K → ℂ) (e : F ≃ₗ[ℂ] alternating I) (b : W ≃ₗ[ℂ] ℂ)
    (he : ∀ k v, e (τ k v) = χ k • wedge (ρ k) (e v))
    (hb : ∀ k w, b (σ k w) = χ k * b w) (hχ : ∀ k, χ k ≠ 0) :
    (Fin r → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap σ := by
  refine equivOfAreas χ e b ?_ hb ?_
  · intro y k v
    rw [he,map_smul,smul_eq_mul,invariant_areaDual hδ ρ hρ]
  intro u
  exact ((equivariant_iff_area hδ ρ hρ χ e b he hb hχ u.toLinearMap).mp
    (u.isIntertwining τ σ)).exists

theorem twistedEquiv_apply (hχ : ∀ k, χ k ≠ 0) (y : Fin r → ℂ) (v : F) :
    b (twistedEquiv hδ ρ hρ χ e b he hb hχ y v) = areaDual δ y (e v) :=
  b.apply_symm_apply _

end ClassicalFPP.SectionEight.Areas
