import ClassicalFPP.ShiftedAlternantTransitions
import ClassicalFPP.ShiftedAlternantNonvanishing
import ClassicalFPP.ShiftedAlternantDeterminant

/-! Nonsingularity of the polynomial matrix on a chamber. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n
local notation "Poly" => MvPolynomial I ℂ

variable {b : Bool} {a c : ℝ} {A : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℂ}

theorem Transitions.det_adjacent (h : Transitions b a c A) (ha : 0 < a)
    (x : I → ℝ) (i : Fin n) :
    ((a:ℂ) + ((x i.castSucc : ℂ) - x i.succ)) *
      (A (x ∘ Equiv.swap i.castSucc i.succ)).det =
    ((a:ℂ) - ((x i.castSucc : ℂ) - x i.succ)) * (A x).det := by
  rcases lt_trichotomy (x i.succ) (x i.castSucc) with hi|hi|hi
  · exact h.det_exchange_of_lt ha x i hi
  · have he : x ∘ Equiv.swap i.castSucc i.succ = x := by
      funext k
      by_cases hk : k = i.castSucc
      · simp [hk,hi]
      by_cases hl : k = i.succ
      · simp [hl,hi]
      simp [Equiv.swap_apply_of_ne_of_ne hk hl]
    simp [he,hi]
  have he : (x ∘ Equiv.swap i.castSucc i.succ) ∘ Equiv.swap i.castSucc i.succ = x :=
    funext fun k ↦ by simp
  have ht := h.det_exchange_of_lt ha (x ∘ Equiv.swap i.castSucc i.succ) i (by simpa using hi)
  rw [he] at ht
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at ht
  rw [show (x i.succ : ℂ) - x i.castSucc = -((x i.castSucc : ℂ) - x i.succ) from
    (neg_sub _ _).symm,sub_neg_eq_add,← sub_eq_add_neg] at ht
  exact ht.symm

theorem Transitions.det_terminal (h : Transitions true a c A) (x : I → ℝ) :
    ((c:ℂ) + x l) * (A (reflect l x)).det = ((c:ℂ) - x l) * (A x).det := by
  rcases lt_trichotomy 0 (x l) with hx|hx|hx
  · exact h.det_end_of_pos x hx
  · have he : reflect l x = x := by
      funext k
      by_cases hk : k = l <;> simp [reflect,hk,← hx]
    simp [he,← hx]
  have he : reflect l (reflect l x) = x := by
    funext k
    by_cases hk : k = l <;> simp [reflect,hk]
  have ht := h.det_end_of_pos (reflect l x) (by simpa [reflect] using hx)
  rw [he,show reflect l x l = - x l by simp [reflect],Complex.ofReal_neg,
    sub_neg_eq_add,← sub_eq_add_neg] at ht
  exact ht.symm

/-- Evaluate the matrix at real exponents. -/
def matrixAt {κ : Type} (F : Matrix I κ Poly) (x : I → ℝ) : Matrix I κ ℂ :=
  F.map (eval fun k ↦ (x k : ℂ))

theorem eval_det (F : Matrix I I Poly) (x : I → ℝ) :
    eval (fun k ↦ (x k : ℂ)) F.det = (matrixAt F x).det :=
  RingHom.map_det _ _

theorem matrix_equations {F : Matrix I I Poly}
    (h : Transitions b a c (matrixAt F)) (ha : 0 < a) :
    Equations b a c F.det := by
  apply equations_of_real
  · intro i x
    rw [eval_det F (fun k ↦ x (Equiv.swap i.castSucc i.succ k)),eval_det F x]
    exact h.det_adjacent ha x i
  intro hb x
  subst b
  rw [eval_det,eval_det]
  exact h.det_terminal x

/-- The columns span the full multiplicity space on the chamber,
provided the generic determinant is nonzero and the indicated end
factor does not vanish. Equal adjacent exponents are permitted. -/
theorem matrix_nonsingular {F : Matrix I I Poly}
    (h : Transitions b a c (matrixAt F)) (ha : 0 < a)
    (hd : ∀ i j, (F i j).totalDegree ≤ if b then 2*j.val+1 else j.val)
    (hn : F.det ≠ 0) {x : I → ℝ} (hx : Antitone x)
    (he : b = true → 0 ≤ x l ∧ 0 < c + x l) :
    (matrixAt F x).det ≠ 0 := by
  rw [← eval_det]
  apply nonvanishing (matrix_equations h ha) _ hn ha hx he
  refine (degree_det F _ hd).trans ?_
  cases b
  · rw [unsigned_size]
    exact le_rfl
  rw [size_eq_sum]
  apply le_of_eq
  have hs := Equiv.sum_comp (Fin.revPerm (n := n+1)) (fun i ↦ 2*i.val+1)
  refine hs.symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change 2*i.rev.val+1 = 2*(n-i.val)+1
  simp [Fin.val_rev]

end ClassicalFPP.ShiftedAlternant
