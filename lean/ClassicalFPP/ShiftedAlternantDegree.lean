import SharedGK.Modules.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Monad

/-! The leading terms of a polynomial satisfying a shifted reflection identity. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {ι : Type} {F G β : MvPolynomial ι ℂ}

/-- Evaluation on the real subspace determines a complex polynomial. -/
theorem ext_real (h : ∀ x : ι → ℝ, eval (fun i ↦ (x i : ℂ)) F =
    eval (fun i ↦ (x i : ℂ)) G) : F = G := by
  apply MvPolynomial.funext_set (fun _ ↦ Set.range Complex.ofReal)
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  choose y hy using fun i ↦ hx i (Set.mem_univ _)
  have he : (fun i ↦ (y i : ℂ)) = x := funext hy
  exact he ▸ h y

/-- The sum of the exponents of a monomial. -/
def size (s : ι →₀ ℕ) : ℕ := s.sum (fun _ e ↦ e)

theorem size_eq_sum [Fintype ι] (s : ι →₀ ℕ) : size s = ∑ i, s i :=
  Finsupp.sum_fintype _ _ (fun _ ↦ rfl)

/-- A reflection changes the sign of the highest homogeneous part.
The constant in the reflection identity may vanish. -/
theorem top_add_eq_zero (a : ℂ) (hβ : β.totalDegree = 1)
    (h : (C a + β)*G = (C a - β)*F)
    (s : ι →₀ ℕ) (hs : F.totalDegree ≤ size s) : coeff s G + coeff s F = 0 := by
  have hb : β ≠ 0 := by intro he; simp [he] at hβ
  have ht : (C a + β).totalDegree = 1 :=
    (totalDegree_add_eq_right_of_totalDegree_lt (by rw [totalDegree_C,hβ]; decide)).trans hβ
  have hp : C a + β ≠ 0 := by intro he; simp [he] at ht
  have hg : G.totalDegree ≤ F.totalDegree := by
    by_cases he : G = 0
    · simp [he]
    have hd := totalDegree_mul (C a - β) F
    rw [← h,totalDegree_mul_of_isDomain hp he,ht] at hd
    have hu := totalDegree_sub (C a) β
    rw [totalDegree_C,hβ] at hu
    omega
  rw [← coeff_add]
  by_cases he : G + F = 0
  · rw [he,coeff_zero]
  have heq : β * (G + F) = C a * (F - G) := by
    linear_combination h
  have hd := totalDegree_mul (C a) (F - G)
  rw [← heq,totalDegree_mul_of_isDomain hb he,hβ,totalDegree_C] at hd
  have hu := totalDegree_sub F G
  apply coeff_eq_zero_of_totalDegree_lt
  change (G + F).totalDegree < size s
  omega

theorem degree_difference {i j : ι} (hij : i ≠ j) :
    (X i - X j : MvPolynomial ι ℂ).totalDegree = 1 := by
  have ht := totalDegree_sub (X i : MvPolynomial ι ℂ) (X j)
  rw [totalDegree_X,totalDegree_X] at ht
  by_contra h
  have hc := totalDegree_eq_zero_iff_eq_C.mp
    (show (X i - X j : MvPolynomial ι ℂ).totalDegree = 0 by omega)
  have h₁ := congrArg (eval (fun _ ↦ (0:ℂ))) hc
  have h₂ := congrArg (eval (Pi.single i (1:ℂ))) hc
  simp only [map_sub,eval_X,eval_C,sub_zero] at h₁
  simp [hij.symm,← h₁] at h₂

end ClassicalFPP.ShiftedAlternant
