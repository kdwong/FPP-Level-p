import SharedGK.Modules.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Polynomial curves in a vector space, with their value and tangent at the origin. -/

noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.CommonPoint

variable {k V W E : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup E] [Module k E]

/-- A polynomial curve is a finite sum of polynomial multiples of vectors.
The final two arguments record its value and derivative at zero. -/
inductive Arc : (k → V) → V → V → Prop where
  | term (p : Polynomial k) (v : V) :
      Arc (fun t ↦ p.eval t • v) (p.eval 0 • v) (p.coeff 1 • v)
  | add {f g : k → V} {v w a b : V} :
      Arc f v a → Arc g w b → Arc (fun t ↦ f t + g t) (v + w) (a + b)

namespace Arc

variable {f : k → V} {v a : V}

theorem const (k : Type) [Field k] [Module k V] (x : V) : Arc (fun _ : k ↦ x) x 0 := by
  simpa [coeff_one] using term (1 : Polynomial k) x

theorem line (x : V) : Arc (fun t : k ↦ t • x) 0 x := by
  simpa using term (X : Polynomial k) x

theorem sum {ι : Type} (s : Finset ι) (p : ι → k → V) (u w : ι → V)
    (h : ∀ i ∈ s, Arc (p i) (u i) (w i)) :
    Arc (fun t ↦ ∑ i ∈ s, p i t) (∑ i ∈ s, u i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const k (0 : V)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem map (h : Arc f v a) (L : V →ₗ[k] W) :
    Arc (fun t ↦ L (f t)) (L v) (L a) := by
  induction h with
  | term p x => simpa only [map_smul] using term p (L x)
  | add _ _ ih jh => simpa only [map_add] using ih.add jh

theorem scalar (h : Arc f v a) (p : Polynomial k) :
    Arc (fun t ↦ p.eval t • f t) (p.eval 0 • v)
      (p.eval 0 • a + p.coeff 1 • v) := by
  induction h with
  | term q x =>
    simpa only [eval_mul, mul_coeff_one, coeff_zero_eq_eval_zero,
      add_smul, smul_smul] using term (p * q) x
  | add _ _ ih jh =>
    simp only [smul_add]
    rw [add_add_add_comm]
    exact ih.add jh

theorem bilinear {g : k → W} {w b : W} (h : Arc f v a) (hg : Arc g w b)
    (B : V →ₗ[k] W →ₗ[k] E) :
    Arc (fun t ↦ B (f t) (g t)) (B v w) (B v b + B a w) := by
  induction h with
  | term p x =>
    simpa only [map_smul, LinearMap.smul_apply] using (hg.map (B x)).scalar p
  | add _ _ ih jh =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm]
    exact ih.add jh

theorem polynomial (h : Arc f v a) (L : Module.Dual k V) :
    ∃ p : Polynomial k, (∀ t, p.eval t = L (f t)) ∧ p.eval 0 = L v ∧ p.coeff 1 = L a := by
  induction h with
  | term p x =>
    refine ⟨p * C (L x), ?_, ?_, ?_⟩
    · intro t; simp
    · simp
    · simp [mul_coeff_one]
  | add _ _ ih jh =>
    obtain ⟨p,hp,hp0,hp1⟩ := ih
    obtain ⟨q,hq,hq0,hq1⟩ := jh
    exact ⟨p + q, fun t ↦ by simp [hp,hq], by simp [hp0,hq0], by simp [hp1,hq1]⟩

/-- A polynomial curve with zero tangent at every point is constant. -/
theorem constant [CharZero k] [Infinite k] (h : ∀ s : k, Arc (fun t ↦ f (t+s)) (f s) 0)
    (r : k) : f r = f 0 := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro L
  rw [map_sub, sub_eq_zero]
  obtain ⟨p,hp,hp0,_⟩ := (h 0).polynomial L
  simp only [add_zero] at hp
  have hd : derivative p = 0 := by
    apply Polynomial.funext
    intro s
    obtain ⟨q,hq,_,hq1⟩ := (h s).polynomial L
    have he : taylor s p = q := by
      apply Polynomial.funext
      intro t
      rw [taylor_eval, hp, hq]
    rw [← taylor_coeff_one, he, hq1, map_zero, eval_zero]
  rw [← hp r, ← hp0, eq_C_of_derivative_eq_zero hd, eval_C, eval_C]

end Arc
end ClassicalFPP.CommonPoint
