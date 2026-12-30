import ClassicalFPP.ShiftedAlternantDegree
import Mathlib.Data.Fin.Tuple.Basic

/-! Restriction of a polynomial to the hyperplane of last coordinate zero. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ}

/-- Append a zero to an ordered row. -/
def pad {R : Type} [Zero R] (x : Fin n → R) : Fin (n+1) → R :=
  Fin.snoc x 0

@[simp] theorem pad_cast {R : Type} [Zero R] (x : Fin n → R) (i : Fin n) :
    pad x i.castSucc = x i := Fin.snoc_castSucc _ _ _

@[simp] theorem pad_last {R : Type} [Zero R] (x : Fin n → R) :
    pad x (Fin.last n) = 0 := Fin.snoc_last _ _

theorem pad_eq {R : Type} [Zero R] {x : Fin (n+1) → R} (hx : x (Fin.last n) = 0) :
    pad (x ∘ Fin.castSucc) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [pad_last,hx]
  exact pad_cast _ _

/-- Substitution of $0$ for the last variable. -/
def restrictLast : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  bind₁ (pad X)

theorem eval_restrictLast (x : Fin n → ℝ) (F : MvPolynomial (Fin (n+1)) ℂ) :
    eval (fun i ↦ (x i : ℂ)) (restrictLast F) = eval (fun i ↦ Complex.ofReal (pad x i)) F := by
  let y := fun i ↦ (x i : ℂ)
  change aeval y (bind₁ (pad X) F) = aeval (fun i ↦ Complex.ofReal (pad x i)) F
  rw [aeval_bind₁]
  have he : (fun i ↦ aeval y (pad (X : Fin n → MvPolynomial (Fin n) ℂ) i)) =
      fun i ↦ Complex.ofReal (pad x i) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [y]
  rw [he]

theorem degree_restrictLast (F : MvPolynomial (Fin (n+1)) ℂ) :
    (restrictLast F).totalDegree ≤ F.totalDegree := by
  let z : Fin (n+1) → MvPolynomial (Fin n) ℂ := pad X
  have hz (i : Fin (n+1)) : (z i).totalDegree ≤ 1 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [z]
  change (bind₁ z F).totalDegree ≤ _
  conv_lhs => rw [F.as_sum,map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hs))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa only [mul_one] using Nat.mul_le_mul_left (s i) (hz i)

end ClassicalFPP.ShiftedAlternant
