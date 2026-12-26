import ClassicalFPP.SectionThreeDeformation
import ClassicalFPP.TensorHermitianFactorization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open scoped TensorProduct

namespace ClassicalFPP.SectionThree

/-- A nonzero subspace on which the restricted form is nondegenerate
contains a nonisotropic vector. No positivity assumption is required. -/
theorem exists_nonisotropic_in_subspace
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (s : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (W₀ : Submodule ℂ W) (hW₀ : W₀ ≠ ⊥)
    (hn : (s.domRestrict₁₂ W₀ W₀).Nondegenerate) :
    ∃ w ∈ W₀, s w w ≠ 0 := by
  let b := s.domRestrict₁₂ W₀ W₀
  have hb : b ≠ 0 := by
    intro hz
    apply hW₀
    apply le_antisymm _ bot_le
    intro w hw
    change w = 0
    have hzero : (⟨w, hw⟩ : W₀) = 0 :=
      hn.1 ⟨w, hw⟩ (fun v ↦ by change b ⟨w, hw⟩ v = 0; rw [hz]; rfl)
    exact congrArg Subtype.val hzero
  have hex : ∃ w : W₀, b w w ≠ 0 := by
    by_contra! h
    exact hb (sesquilinear_eq_zero_of_diagonal b h)
  obtain ⟨w, hw⟩ := hex
  exact ⟨w.val, w.property, hw⟩

section TensorData

variable {J W X : Type*} [AddCommGroup J] [Module ℂ J]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (s : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hs : s.IsSymm)
  (W₀ : Submodule ℂ W) (hW₀ : W₀ ≠ ⊥) (hn : (s.domRestrict₁₂ W₀ W₀).Nondegenerate)
  (HX : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (U T : Submodule ℂ J) (S : Submodule ℂ X)
  (bottom : (J ⊗[ℂ] W) →ₗ[ℂ] X) (c : ℝ) (hc : c ≠ 0)
  (hbottomU : ∀ u ∈ U, ∀ w ∈ W₀, bottom (u ⊗ₜ[ℂ] w) ∈ S)
  (hbottomT : ∀ v ∈ T, ∀ w ∈ W₀, bottom (v ⊗ₜ[ℂ] w) ∈ S)
  (hformU : ∀ u ∈ U, ∀ w ∈ W₀,
    (HX (bottom (u ⊗ₜ[ℂ] w)) (bottom (u ⊗ₜ[ℂ] w))).re = c * (b u u * s w w).re)
  (hformT : ∀ v ∈ T, ∀ w ∈ W₀,
    (HX (bottom (v ⊗ₜ[ℂ] w)) (bottom (v ⊗ₜ[ℂ] w))).re = c * (b v v * s w w).re)

include b s hs W₀ hW₀ hn HX U T S bottom c hc hbottomU hbottomT hformU hformT

/-- A tensor bottom-layer comparison gives the single residual map and
the common nonzero real factor used in the general deformation theorem.
The fixed spectator vector is chosen in the specified lowest-type space. -/
theorem exists_tensor_bottom_layer_slice :
    ∃ w ∈ W₀, s w w ≠ 0 ∧ ∃ (r : ℝ) (f : J →ₗ[ℂ] X), r ≠ 0 ∧
      (∀ x, f x = bottom (x ⊗ₜ[ℂ] w)) ∧
      (∀ u ∈ U, f u ∈ S) ∧ (∀ v ∈ T, f v ∈ S) ∧
      (∀ u ∈ U, (HX (f u) (f u)).re = r * (b u u).re) ∧
      (∀ v ∈ T, (HX (f v) (f v)).re = r * (b v v).re) := by
  obtain ⟨w, hw, hww⟩ := exists_nonisotropic_in_subspace s W₀ hW₀ hn
  have him : (s w w).im = 0 := Complex.conj_eq_iff_im.mp (hs.eq w w)
  have hre : (s w w).re ≠ 0 := fun hz ↦ hww (Complex.ext hz him)
  let r := c * (s w w).re
  let f : J →ₗ[ℂ] X := bottom.comp ((TensorProduct.mk ℂ J W).flip w)
  refine ⟨w, hw, hww, r, f, mul_ne_zero hc hre, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact hbottomU u hu w hw
  · intro v hv
    exact hbottomT v hv w hw
  · intro u hu
    change (HX (bottom (u ⊗ₜ[ℂ] w)) (bottom (u ⊗ₜ[ℂ] w))).re =
      (c * (s w w).re) * (b u u).re
    rw [hformU u hu w hw, Complex.mul_re, him, mul_zero, sub_zero]
    ring
  · intro v hv
    change (HX (bottom (v ⊗ₜ[ℂ] w)) (bottom (v ⊗ₜ[ℂ] w))).re =
      (c * (s w w).re) * (b v v).re
    rw [hformT v hv w hw, Complex.mul_re, him, mul_zero, sub_zero]
    ring

/-- Residual witnesses transfer through the tensor bottom layer. The
spectator form may have either sign on the chosen vector. -/
theorem indefiniteOn_of_tensor_bottom_layer_comparison
    (hpositive : ∃ u ∈ U, 0 < (b u u).re) (hnegative : ∃ v ∈ T, (b v v).re < 0) :
    IndefiniteOn HX S := by
  obtain ⟨w, hw, hww, r, f, hr, hf, hu, ht, hfu, hft⟩ :=
    exists_tensor_bottom_layer_slice b s hs W₀ hW₀ hn HX U T S bottom c hc
      hbottomU hbottomT hformU hformT
  obtain ⟨u, hu₀, hp⟩ := hpositive
  obtain ⟨v, hv₀, hneg⟩ := hnegative
  exact indefiniteOn_of_scaled_witnesses b HX f S r hr u v (hu u hu₀) (ht v hv₀)
    hp hneg (hfu u hu₀) (hft v hv₀)

end TensorData
end ClassicalFPP.SectionThree
