import ClassicalFPP.RetainedLieResults
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! Testing split parameters and coefficient forms on the real parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace ClassicalFPP

variable {g₀ : Type} [LieRing g₀] [LieAlgebra ℝ g₀]
  {q : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀)}
local notation "σ" => complexificationConjugation g₀

/-- Two conjugate elements of a complex Lie subalgebra have a
common real and imaginary decomposition inside the subalgebra. -/
theorem conjugate_parabolic_parts (U V : q) (hc : (σ) U.val = V.val) :
    ∃ (A B : q) (X Y : g₀), A.val = (1 : ℂ) ⊗ₜ[ℝ] X ∧ B.val = (1 : ℂ) ⊗ₜ[ℝ] Y ∧
      U = A + Complex.I • B ∧ V = A - Complex.I • B := by
  let X := complexificationPart Complex.reLm U.val
  let Y := complexificationPart Complex.imLm U.val
  let a := (1 : ℂ) ⊗ₜ[ℝ] X
  let b := (1 : ℂ) ⊗ₜ[ℝ] Y
  have hu : U.val = a + Complex.I • b := by
    dsimp only [a, b]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact complexification_eq_parts _
  have hv : V.val = a - Complex.I • b := by
    rw [← hc, hu]
    dsimp only [a, b]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, map_add,
      complexificationConjugation_tmul, map_one, complexificationConjugation_tmul,
      Complex.conj_I, TensorProduct.neg_tmul, sub_eq_add_neg]
  have ha : a ∈ q := by
    have h₂ : (2 : ℂ) • a ∈ q := by
      rw [show (2 : ℂ) • a = U.val + V.val by rw [hu, hv, two_smul]; abel]
      exact q.add_mem U.property V.property
    simpa only [inv_smul_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)] using
      q.smul_mem (2 : ℂ)⁻¹ h₂
  have hb : b ∈ q := by
    have hI : Complex.I • b ∈ q := by
      rw [show Complex.I • b = U.val - a by rw [hu, add_sub_cancel_left]]
      exact q.sub_mem U.property ha
    simpa only [inv_smul_smul₀ Complex.I_ne_zero] using q.smul_mem Complex.I⁻¹ hI
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, X, Y, rfl, rfl, Subtype.ext hu, Subtype.ext hv⟩

/-- A functional real on the real parabolic commutes with conjugation. -/
theorem parabolic_character_conjugate (ζ : Module.Dual ℂ q)
    (hr : ∀ (A : q) (X : g₀), A.val = (1 : ℂ) ⊗ₜ[ℝ] X → (ζ A).im = 0)
    (U V : q) (hc : (σ) U.val = V.val) : ζ V = conj (ζ U) := by
  obtain ⟨A, B, X, Y, ha, hb, hu, hv⟩ := conjugate_parabolic_parts U V hc
  simp only [hu, hv, map_neg, map_add, map_smul, smul_eq_mul, map_mul,
    Complex.conj_I, Complex.conj_eq_iff_im.mpr (hr A X ha),
    Complex.conj_eq_iff_im.mpr (hr B Y hb), neg_mul, sub_eq_add_neg]

/-- The skew-adjointness identities on real directions extend to
all conjugate pairs in the parabolic. -/
theorem parabolic_action_skew {E : Type} [AddCommGroup E] [Module ℂ E]
    (ρ : q →ₗ[ℂ] Module.End ℂ E) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hr : ∀ (A : q) (X : g₀), A.val = (1 : ℂ) ⊗ₜ[ℝ] X →
      ∀ v w, b (ρ A v) w + b v (ρ A w) = 0)
    (U V : q) (hc : (σ) U.val = V.val) (v w : E) :
    b (ρ V v) w + b v (ρ U w) = 0 := by
  obtain ⟨A, B, X, Y, ha, hb, hu, hv⟩ := conjugate_parabolic_parts U V hc
  rw [hu, hv]
  simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_smulₛₗ, Complex.conj_I, RingHom.id_apply, smul_eq_mul]
  linear_combination hr A X ha v w + Complex.I * hr B Y hb v w

end ClassicalFPP
