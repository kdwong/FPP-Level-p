import SharedGK.Modules.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Differentiation of finite sums of scalar curves in arbitrary complex vector spaces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

namespace ClassicalFPP.EnvelopingPowers

variable {V W E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]

/-- The curve is a finite sum of scalar multiples of fixed vectors.
Each coefficient is differentiable at s and a is its vector derivative.
This definition uses no topology on the vector space. -/
inductive FiniteDerivative (s : ℝ) : (ℝ → V) → V → Prop where
  | term {p : ℝ → ℂ} {p' : ℂ} (h : HasDerivAt p p' s) (v : V) :
      FiniteDerivative s (fun t ↦ p t • v) (p' • v)
  | add {f g : ℝ → V} {a b : V} :
      FiniteDerivative s f a → FiniteDerivative s g b →
      FiniteDerivative s (fun t ↦ f t + g t) (a + b)

namespace FiniteDerivative

variable {s : ℝ} {f : ℝ → V} {a : V}

theorem const (s : ℝ) (v : V) : FiniteDerivative s (fun _ ↦ v) 0 := by
  simpa using term (hasDerivAt_const s (1 : ℂ)) v

theorem map (h : FiniteDerivative s f a) (L : V →ₗ[ℂ] W) :
    FiniteDerivative s (fun t ↦ L (f t)) (L a) := by
  induction h with
  | term hp x => simpa only [map_smul] using term hp (L x)
  | add _ _ ih jh =>
      simp only [map_add]
      exact ih.add jh

theorem scalar (h : FiniteDerivative s f a) {p : ℝ → ℂ} {p' : ℂ}
    (hp : HasDerivAt p p' s) :
    FiniteDerivative s (fun t ↦ p t • f t) (p s • a + p' • f s) := by
  induction h with
  | term hq x =>
    simpa only [Pi.mul_apply, add_smul, smul_smul, add_comm] using term (hp.mul hq) x
  | add _ _ ih jh =>
    simp only [smul_add]
    rw [add_add_add_comm]
    exact ih.add jh

theorem bilinear {g : ℝ → W} {b : W} (h : FiniteDerivative s f a)
    (hg : FiniteDerivative s g b) (B : V →ₗ[ℂ] W →ₗ[ℂ] E) :
    FiniteDerivative s (fun t ↦ B (f t) (g t)) (B (f s) b + B a (g s)) := by
  induction h with
  | term hp x =>
    simpa only [map_smul,LinearMap.smul_apply] using (hg.map (B x)).scalar hp
  | add _ _ ih jh =>
    simp only [map_add,LinearMap.add_apply]
    rw [add_add_add_comm]
    exact ih.add jh

theorem dual (h : FiniteDerivative s f a) (L : Module.Dual ℂ V) :
    HasDerivAt (fun t ↦ L (f t)) (L a) s := by
  induction h with
  | term hp v => simpa only [map_smul,smul_eq_mul] using hp.mul_const (L v)
  | add _ _ ih jh =>
      simp only [map_add]
      exact ih.add jh

theorem constant (h : ∀ s : ℝ, FiniteDerivative s f 0) (t r : ℝ) : f t = f r := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  rw [map_sub,sub_eq_zero]
  exact is_const_of_deriv_eq_zero (f := fun z ↦ L (f z))
    (fun s ↦ ((h s).dual L).differentiableAt)
    (fun s ↦ ((h s).dual L).deriv.trans (map_zero L)) t r

end FiniteDerivative
end ClassicalFPP.EnvelopingPowers
