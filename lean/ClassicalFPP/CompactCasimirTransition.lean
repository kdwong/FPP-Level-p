import ClassicalFPP.CompactTransition
import Mathlib.Tactic.Module

noncomputable section

namespace ClassicalFPP

/-- The Casimir commutator gives the transition constant in Lemma 3.9.
The scalar identity is stated after multiplication by the Laplacian
normalization, so it also covers a zero normalization. -/
theorem compact_casimir_transition
    {U V T : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
    (C M N : Module.End ℂ V) (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] T)
    (b ρ u cU cT : ℂ)
    (hcomm : b • (C.comp M - M.comp C) = (2 * ρ) • M - (2 * b) • N)
    (hU : C.comp i = cU • i) (hT : p.comp C = cT • p) :
    p.comp (((u + ρ) • M - b • N).comp i) =
      (u + b * (cT - cU) / 2) • p.comp (M.comp i) := by
  ext x
  have hCx : C (i x) = cU • i x := LinearMap.congr_fun hU x
  have hpC (v : V) : p (C v) = cT • p v := LinearMap.congr_fun hT v
  have he := congrArg p (LinearMap.congr_fun hcomm (i x))
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    map_smul, map_sub, hpC, hCx] at he
  change p ((u + ρ) • M (i x) - b • N (i x)) =
    (u + b * (cT - cU) / 2) • p (M (i x))
  rw [map_sub, map_smul, map_smul]
  apply smul_right_injective T (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    _ = (2 * u) • p (M (i x)) + ((2 * ρ) • p (M (i x)) - (2 * b) • p (N (i x))) := by module
    _ = (2 * u) • p (M (i x)) + b • (cT • p (M (i x)) - cU • p (M (i x))) := by rw [he]
    _ = _ := by module

/-- Nonzero projected multiplication identifies the transition constant
with the normalized difference of Casimir eigenvalues. -/
theorem compact_casimir_transition_constant
    {U V T : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
    (C M N : Module.End ℂ V) (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] T)
    (b ρ u cU cT κ : ℂ)
    (hcomm : b • (C.comp M - M.comp C) = (2 * ρ) • M - (2 * b) • N)
    (hU : C.comp i = cU • i) (hT : p.comp C = cT • p)
    (hne : p.comp (M.comp i) ≠ 0)
    (hκ : p.comp (((u + ρ) • M - b • N).comp i) = (u + κ) • p.comp (M.comp i)) :
    κ = b * (cT - cU) / 2 := by
  exact add_left_cancel (smul_left_injective ℂ hne
    (hκ.symm.trans (compact_casimir_transition C M N i p b ρ u cU cT hcomm hU hT)))

end ClassicalFPP
