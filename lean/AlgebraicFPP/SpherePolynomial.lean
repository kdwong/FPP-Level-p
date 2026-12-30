import AlgebraicFPP.SphereInterpolation
import AlgebraicFPP.SphereFactors
import Mathlib.Tactic.Module

/-! The three possible shifts of the compact Casimir after evaluation. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Ω : End ℂ V} {D : Set ℂ} {k t : ℂ}

def cubicOperator (R : End ℂ V) (q : ℂ) : End ℂ V :=
  R.comp (R.comp R) - (2 : ℂ) • R.comp R + (1-q) • R

theorem cubicOperator_apply (R : End ℂ V) (q : ℂ) (x : V) :
    cubicOperator R q x = R (R (R x)) - (2 : ℂ) • R (R x) + (1-q) • R x := rfl

theorem cubicOperator_eigen (c b : ℂ) (v : V) (hv : Ω v = b • v) :
    cubicOperator (shift Ω c) (4*c+k) v = cubic k c (b-c) • v := by
  have he := shift_eigen Ω c b v hv
  rw [cubicOperator_apply, he, map_smul, he, map_smul, map_smul, he, cubic]
  module

private def remainder (h : Weights Ω D) (F : SpectrumFactors D k t) (c : ℂ) : End ℂ V :=
  let R := shift Ω c
  let Δ := discriminant k t c
  Δ • h.multiplier F.value - (F.value c : ℂ) •
    (Δ • LinearMap.id + (2 : ℂ) • R.comp R - (2*(t+2)) • R)

private theorem remainder_apply (h : Weights Ω D) (F : SpectrumFactors D k t) (c : ℂ) (v : V) :
    remainder h F c v =
      discriminant k t c • h.multiplier F.value v - (F.value c : ℂ) •
      (discriminant k t c • v + (2 : ℂ) • shift Ω c (shift Ω c v) -
        (2*(t+2)) • shift Ω c v) := rfl

private theorem remainder_multiple (h : Weights Ω D) (F : SpectrumFactors D k t)
    (c : ℂ) (hc : c ∈ D) (b : ℂ) :
    ∃ a : ℂ, ∀ v, Ω v = b • v →
      remainder h F c v = a • cubicOperator (shift Ω c) (4*c+k) v := by
  let u := discriminant k t c * (F.value b : ℂ) - (F.value c : ℂ) *
    (discriminant k t c + 2*(b-c)^2 - 2*(t+2)*(b-c))
  have he : u = (u / cubic k c (b-c)) * cubic k c (b-c) := by
    by_cases hx : cubic k c (b-c) = 0
    · have hu : u = 0 := sub_eq_zero.mpr (F.interpolation c hc b hx)
      rw [hx, mul_zero, hu]
    exact (div_mul_cancel₀ u hx).symm
  refine ⟨u / cubic k c (b-c), fun v hv ↦ ?_⟩
  rw [cubicOperator_eigen c b v hv, smul_smul, ← he]
  have hb := shift_eigen Ω c b v hv
  rw [remainder_apply, h.multiplier_apply _ b hv, hb, map_smul, hb]
  unfold u
  module

/-- If all the indicated moments vanish then the multiplier, after
evaluation, is given by a polynomial of degree at most two. -/
theorem evaluated_multiplier (h : Weights Ω D) (F : SpectrumFactors D k t)
    (c : ℂ) (hc : c ∈ D) (e : V →ₗ[ℂ] W) (x : V)
    (hx : cubicOperator (shift Ω c) (4*c+k) x ∈ invisible (shift Ω c) e) :
    discriminant k t c • e (h.multiplier F.value x) = (F.value c : ℂ) •
      (discriminant k t c • e x + (2 : ℂ) • e (shift Ω c (shift Ω c x)) -
        (2*(t+2)) • e (shift Ω c x)) := by
  have ha (b : ℂ) (_ : b ∈ D) (v : V) (hv : Ω v = b • v) :
      Ω (cubicOperator (shift Ω c) (4*c+k) v) = b • cubicOperator (shift Ω c) (4*c+k) v := by
    rw [cubicOperator_eigen c b v hv, map_smul, hv, smul_comm]
  have hm := mem_of_spectral_multiple h _ (remainder h F c) ha
    (fun b _ ↦ remainder_multiple h F c hc b) _ (invisible_stable Ω c e) x hx
  have he : e (remainder h F c x) = 0 := invisible_ker _ _ hm
  rw [remainder_apply, map_sub, map_smul, map_smul, map_sub, map_add, map_smul, map_smul,
    map_smul, sub_eq_zero] at he
  exact he

end ClassicalFPP.OrdinaryInduction.Angular.Sphere
