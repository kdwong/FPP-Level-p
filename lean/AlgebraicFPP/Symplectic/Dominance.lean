import SharedGK.Modules.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div

/-! Dominance of a family admitting polynomial curves with prescribed tangents. -/

noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2000

namespace ClassicalFPP.CommonPoint

variable {k I J : Type} [Field k] [Infinite k]

/-- If a polynomial vanishes along polynomial curves through zero with
all possible initial velocities, its first nonzero homogeneous part would
vanish identically. -/
theorem vanishing_at_zero (P : MvPolynomial I k)
    (h : ∀ y : I → k, ∃ v : I → Polynomial k,
      (∀ i, (v i).eval 0 = y i) ∧
        ∀ t : k, eval (fun i ↦ t * (v i).eval t) P = 0) :
    P = 0 := by
  classical
  by_contra hP
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image P.support
    (fun d ↦ d.degree) (support_nonempty.mpr hP)
  let n := m.degree
  have hcomponent : homogeneousComponent n P = 0 := by
    apply MvPolynomial.funext
    intro y
    obtain ⟨v,hv,hvanish⟩ := h y
    let Q : Polynomial k := ∑ d ∈ P.support,
      Polynomial.C (P.coeff d) * Polynomial.X ^ (d.degree - n) *
        ∏ i ∈ d.support, v i ^ d i
    have hQ : Polynomial.X ^ n * Q = (0 : Polynomial k) := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_zero, ← hvanish t, eval_eq]
      dsimp only [Q]
      rw [Finset.mul_sum, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl
      intro d hd
      have hn : n ≤ d.degree := hmin d hd
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_prod, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
      calc
        _ = P.coeff d * (t ^ n * t ^ (d.degree - n)) *
            (∏ i ∈ d.support, (v i).eval t ^ d i) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hn]; ring
    have hzero : Q = 0 := (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
    have hev := congrArg (Polynomial.eval (0 : k)) hzero
    rw [map_zero, homogeneousComponent_apply, map_sum, Finset.sum_filter]
    dsimp only [Q] at hev
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum] at hev
    refine Eq.trans ?_ hev
    apply Finset.sum_congr rfl
    intro d hd
    have hn : n ≤ d.degree := hmin d hd
    by_cases he : d.degree = n
    · simp only [he, if_true, tsub_self, pow_zero, mul_one, eval_monomial,
        Finsupp.prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_pow, hv]
    · have hpos : d.degree - n ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hn (Ne.symm he))
      simp [he, hpos]
  have hcoeff := congrArg (coeff m) hcomponent
  rw [coeff_homogeneousComponent, if_pos (show m.degree = n from rfl), coeff_zero] at hcoeff
  exact (mem_support_iff.mp hm) hcoeff


omit [Infinite k] in
lemma eval_substitution (f : I → MvPolynomial J k) (u : J → k) (P : MvPolynomial I k) :
    eval u (aeval f P) = eval (fun i ↦ eval u (f i)) P := by
  rw [aeval_eq_bind₁]
  exact aeval_bind₁ u f P

/-- A subset with polynomial curves of every prescribed tangent at one
point is Zariski dense. -/
theorem dense_of_tangents {S : Set (I → k)} (x : I → k)
    (h : ∀ y : I → k, ∃ u : I → Polynomial k,
      (∀ i, (u i).eval 0 = x i) ∧ (∀ i, (u i).coeff 1 = y i) ∧
        ∀ t, (fun i ↦ (u i).eval t) ∈ S)
    (P : MvPolynomial I k) (hP : ∀ z ∈ S, eval z P = 0) : P = 0 := by
  let f : I → MvPolynomial I k := fun i ↦ X i + C (x i)
  have heval (z : I → k) : eval z (aeval f P) = eval (fun i ↦ z i + x i) P := by
    rw [eval_substitution]
    simp [f]
  have hzero : aeval f P = 0 := by
    apply vanishing_at_zero
    intro y
    obtain ⟨u,hu,hu',hS⟩ := h y
    have hx (i : I) : Polynomial.X ∣ u i - Polynomial.C (x i) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      simp [hu]
    choose v hv using hx
    refine ⟨v,?_,?_⟩
    · intro i
      have h1 := congrArg (fun p : Polynomial k ↦ p.coeff 1) (hv i)
      simpa [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, hu'] using h1.symm
    · intro t
      have ht (i : I) : t * (v i).eval t + x i = (u i).eval t := by
        have e := congrArg (Polynomial.eval t) (hv i)
        rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at e
        exact (sub_eq_iff_eq_add.mp e).symm
      rw [heval]
      simp only [ht]
      exact hP _ (hS t)
  apply MvPolynomial.funext
  intro z
  have e := heval (fun i ↦ z i - x i)
  rw [hzero, map_zero] at e
  simpa only [sub_add_cancel, map_zero] using e.symm

/-- A polynomial parametrization whose image contains such curves induces
an injection on coordinate rings. -/
theorem injective_of_tangents (f : I → MvPolynomial J k) (x : I → k)
    (h : ∀ y : I → k, ∃ u : I → Polynomial k,
      (∀ i, (u i).eval 0 = x i) ∧ (∀ i, (u i).coeff 1 = y i) ∧
        ∀ t, ∃ b : J → k, ∀ i, eval b (f i) = (u i).eval t) :
    Function.Injective (aeval f : MvPolynomial I k →ₐ[k] MvPolynomial J k) := by
  intro P Q e
  apply sub_eq_zero.mp
  apply dense_of_tangents (S := Set.range fun b : J → k ↦ fun i ↦ eval b (f i)) x
  · intro y
    obtain ⟨u,h0,h1,ht⟩ := h y
    refine ⟨u,h0,h1,fun t ↦ ?_⟩
    obtain ⟨b,hb⟩ := ht t
    exact ⟨b,_root_.funext hb⟩
  · rintro _ ⟨b,rfl⟩
    rw [← eval_substitution, map_sub, e, sub_self, map_zero]

end ClassicalFPP.CommonPoint
