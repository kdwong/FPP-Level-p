import AlgebraicFPP.VariationProduct
import Mathlib.Analysis.Calculus.MeanValue

/-! Infinitesimal intertwining integrated along a one-parameter group. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.Variation

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]


theorem intertwines_real_groups [FiniteDimensional ℂ V]
    (A : ℝ → End ℂ V) (G : ℝ → End ℂ W) (T : End ℂ V) (f : W →ₗ[ℂ] V)
    (ha : A 0 = 1) (hg : G 0 = 1) (ha' : ∀ s t, A (s+t) = A s * A t)
    (hg' : ∀ s t, G (s+t) = G s * G t)
    (hA : ∀ v, Derivative (fun t ↦ A t v) (T v))
    (hG : ∀ w, Derivative (fun t ↦ f (G t w)) (T (f w))) (t : ℝ) (w : W) :
    f (G t w) = A t (f w) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  let p := fun s : ℝ ↦ l (A (t-s) (f (G s w)))
  have hd (s : ℝ) : HasDerivAt p 0 s := by
    have he := (hG (G s w)).apply (A := fun u ↦ A (-u)) (T := -T)
      (fun v ↦ (hA v).reverse)
    have hh := he (l.comp (A (t-s)))
    rw [neg_zero,ha,hg,End.one_apply,End.one_apply,LinearMap.neg_apply,add_neg_cancel,map_zero] at hh
    have ht : (fun u ↦ p (u+s)) =
        (fun u ↦ l.comp (A (t-s)) (A (-u) (f (G u (G s w))))) := by
      funext u
      dsimp only [p,LinearMap.comp_apply]
      rw [show t - (u+s) = t - s + -u by abel,ha',hg',End.mul_apply,End.mul_apply]
    have h : HasDerivAt (fun u ↦ p (u+s)) 0 (s-s) := by rw [ht,sub_self]; exact hh
    simpa only [sub_add_cancel] using h.comp_sub_const s s
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa only [p,sub_self,sub_zero,ha,hg,End.one_apply] using hc

end ClassicalFPP.Variation
