import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeEvaluation

/-! The only possible obstruction on the adjacent compact type. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : Mat →ₗ⁅ℂ⁆ End ℂ W) {s t : ℂ} {v : W}

variable {F : Type} [AddCommGroup F] [Module ℂ F] (φ : W →ₗ[ℂ] F) {σ u : ℂ}


variable (S : Submodule ℂ W) (hs : ∀ a w, w ∈ S → d a w ∈ S)
include hs in
theorem stable_descend (hv : v ∈ S) (a b : ℂ) : descend d a b v ∈ S := by
  have lower₀ : lower d a v ∈ S :=
    S.add_mem (S.smul_mem _ (hs _ _ hv)) (hs _ _ (hs _ _ hv))
  have middle₀ : middle d a (d V v) ∈ S :=
    S.add_mem (S.smul_mem _ (hs _ _ (hs _ _ hv)))
      (S.smul_mem _ (hs _ _ (hs _ _ (hs _ _ hv))))
  have upper₀ : upper d a (d V (d V v)) ∈ S :=
    S.sub_mem (S.smul_mem _ (hs _ _ (hs _ _ (hs _ _ hv))))
      (hs _ _ (hs _ _ (hs _ _ (hs _ _ hv))))
  exact S.sub_mem (S.sub_mem (S.smul_mem _ lower₀) (S.smul_mem _ middle₀)) upper₀

variable {d φ S} {L k : ℕ} {y : ℝ}

include hs in
/-- Suppose the kernel contains no nonzero evaluation of a highest vector
of the least type. A nonzero evaluation in its first two compact strings
forces the reducibility parameter, and the second string must be present. -/
theorem Evaluation.obstruction (a : Evaluation d φ σ (y:ℂ))
    (hk : 2 ≤ k) (hle : k ≤ L)
    (lowest : ∀ w ∈ S, High d L k w → φ w = 0)
    (strings : ∀ (p q : ℤ) (w : W), Wt d p q w → φ w ≠ 0 →
        (L:ℤ) ≤ |p| ∧ (k:ℤ) ≤ |q|)
    (h : Wt d L k v) (hx : d X v = 0) (hu : d U (d U v) = 0)
    (hv : v ∈ S) (hn : φ v ≠ 0) :
    d U v ≠ 0 ∧ y = ((L:ℝ)-k+2)/2 := by
  have tr : High d ((L:ℂ)+1) ((k:ℂ)-1) (d U v) := by
    refine ⟨h.byU.at_eq rfl (by ring),?_,hu⟩
    rw [act,brXU,hx,map_zero,map_zero,LinearMap.zero_apply,add_zero]
  have no : d U v ≠ 0 := fun he ↦ hn (lowest v hv ⟨h,hx,he⟩)
  have hf := lowest _ (S.sub_mem (S.smul_mem _ hv) (hs _ _ (hs _ _ hv))) (top_component v h hx hu)
  rw [map_sub,map_smul,sub_eq_zero] at hf
  have z₀ : ((L:ℂ)-k+2) ≠ 0 := by
    have h₀ : (0:ℝ) < (L:ℝ)-k+2 := by
      have : (k:ℝ) ≤ L := by exact_mod_cast hle
      linarith
    exact_mod_cast h₀.ne'
  have hh : φ (d V (d U v)) ≠ 0 := hf ▸ smul_ne_zero z₀ hn
  have hy : φ (d Y (d U v)) = 0 := by
    by_contra hy
    have hb := (strings L ((k:ℤ)-2) _ (tr.byY.at_eq (by push_cast;ring) (by push_cast;ring)) hy).2
    rw [abs_eq_max_neg] at hb
    omega
  have hz : φ (d Y (d V (d V (d U v)))) = 0 := by
    by_contra hz
    have hb := (strings ((L:ℤ)-2) k _ (tr.byV.byV.byY.at_eq (by push_cast;ring)
      (by push_cast;ring)) hz).1
    rw [abs_eq_max_neg] at hb
    omega
  have H := tr.descend
  rw [add_sub_cancel_right,sub_add_cancel] at H
  have he := lowest _ (stable_descend d S hs (hs _ _ hv) _ _) H
  rw [a.descend tr hy hz, smul_eq_zero,or_iff_left hh] at he
  have h₁ : (L:ℂ)+1+(k-1) ≠ 0 := by
    have : (0:ℝ) < (L:ℝ)+1+(k-1) := by
      have : (2:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    exact_mod_cast this.ne'
  have h₂ : (L:ℂ)+1-(k-1)-1 ≠ 0 := by
    have : (0:ℝ) < (L:ℝ)+1-(k-1)-1 := by
      have : (k:ℝ) ≤ L := by exact_mod_cast hle
      linarith
    exact_mod_cast this.ne'
  have hz := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero a.nonzero h₁) h₂)
  have hR := congrArg Complex.re hz
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.natCast_re,
    Complex.one_re,Complex.zero_re,Complex.mul_re,Complex.ofReal_im, mul_zero,
    Complex.re_ofNat] at hR
  exact ⟨no,by linarith⟩

#print axioms Evaluation.obstruction
end ClassicalFPP.SectionSeven.PlaneExchange
