import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.Module

/-! The two noncompact coefficients from the split rank-one subalgebra. -/
noncomputable section
namespace ClassicalFPP.SectionEight
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 720000

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {T E F : g}

/-- If $A=E+F$, then $T-(E-F)$ has $A$-weight two. -/
theorem plane_positive_root (h : IsSl2Triple T E F) :
    ⁅E + F,T - (E - F)⁆ = (2:ℂ) • (T - (E - F)) := by
  have he : ⁅E,T⁆ = -(2 • E) := by rw [← lie_skew,h.lie_h_e_nsmul]
  have hf : ⁅F,T⁆ = 2 • F := by rw [← lie_skew,h.lie_h_f_nsmul,neg_neg]
  have hfe : ⁅F,E⁆ = -T := by rw [← lie_skew,h.lie_e_f]
  rw [add_lie,lie_sub,lie_sub,lie_sub,lie_sub,he,hf,lie_self,lie_self,hfe,h.lie_e_f]
  simp only [two_smul]
  abel

/-- A nonzero restricted root acts trivially on the inducing fibre
whenever the split element acts there by a scalar. -/
theorem evaluate_positive_root (a : g →ₗ⁅ℂ⁆ Module.End ℂ V) (b : V →ₗ[ℂ] W)
    {A X : g} {z₀ α : ℂ} (hα : α ≠ 0) (hx : ⁅A,X⁆ = α • X)
    (ha : ∀ v, b (a A v) = z₀ • b v) (D : Module.End ℂ W)
    (hd : ∀ v, b (a X v) = D (b v)) (v : V) : b (a X v) = 0 := by
  apply smul_right_injective W hα
  change α • b (a X v) = α • (0 : W)
  rw [smul_zero,← map_smul,← LinearMap.smul_apply,← map_smul,← hx,LieHom.map_lie]
  change b (a A (a X v) - a X (a A v)) = 0
  rw [map_sub,ha,hd,hd,ha,map_smul,sub_self]

/-- Evaluation of the two noncompact root vectors. The inducing character
has compact weight $2t$ and normalized split exponent $2z$. -/
theorem plane_evaluation (a : g →ₗ⁅ℂ⁆ Module.End ℂ V) (b : V →ₗ[ℂ] W)
    (h : IsSl2Triple T E F) {t z : ℂ}
    (ha : ∀ v, b (a (E + F) v) = (2*z) • b v)
    (D : Module.End ℂ W) (hd : ∀ v, b (a (T - (E - F)) v) = D (b v))
    (s : V) (hs : a T s = (2*t) • s) :
    b (a E s) = (z+t) • b s ∧ b (a F s) = (z-t) • b s := by
  have hn := evaluate_positive_root a b (by norm_num : (2:ℂ) ≠ 0)
    (plane_positive_root h) ha D hd s
  have hsum : b (a E s) + b (a F s) = (2*z) • b s := by
    rw [← map_add,← LinearMap.add_apply,← map_add,ha]
  have hdiff : b (a E s) - b (a F s) = (2*t) • b s := by
    rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero,hs,map_smul] at hn
    rw [← map_sub,← LinearMap.sub_apply,← map_sub,← hn]
  constructor
  · apply smul_right_injective W (show (2:ℂ) ≠ 0 by norm_num)
    calc
      _ = (b (a E s) + b (a F s)) + (b (a E s) - b (a F s)) := by module
      _ = _ := by rw [hsum,hdiff]; module
  apply smul_right_injective W (show (2:ℂ) ≠ 0 by norm_num)
  calc
    _ = (b (a E s) + b (a F s)) - (b (a E s) - b (a F s)) := by module
    _ = _ := by rw [hsum,hdiff]; module

end ClassicalFPP.SectionEight
