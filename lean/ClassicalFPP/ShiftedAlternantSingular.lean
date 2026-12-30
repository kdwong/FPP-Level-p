import ClassicalFPP.ShiftedAlternantReduction
import ClassicalFPP.ShiftedAlternantMatrix

/-! The singular end of the signed multiplicity matrix. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+2)
local notation "l" => Fin.last n
local notation "m" => Fin.last (n+1)

variable {κ : Type} {a : ℝ}

theorem zero_last_row {F : Matrix I κ (MvPolynomial I ℂ)}
    (h : Transitions true a 0 (matrixAt F)) {x : I → ℝ} (hx : x l = 0) (j : κ) :
    matrixAt F x l j = 0 := by
  let p := F l j
  have hn (z : I → ℝ) (hz : 0 < z l) :
      matrixAt F (reflect l z) l j = - matrixAt F z l j := by
    have th := (h.terminal rfl z hz).2 j
    rw [Complex.ofReal_zero,zero_add,zero_sub,neg_mul,← mul_neg] at th
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne') th
  have he (z : I → ℝ) :
      (z l : ℂ) * (matrixAt F (reflect l z) l j + matrixAt F z l j) = 0 := by
    rcases lt_trichotomy 0 (z l) with hz|hz|hz
    · rw [hn z hz,neg_add_cancel,mul_zero]
    · rw [← hz,Complex.ofReal_zero,zero_mul]
    have ht := hn (reflect l z) (by simpa [reflect] using hz)
    have hs : reflect l (reflect l z) = z := by
      funext k
      by_cases hk : k = l <;> simp [reflect,hk]
    rw [hs] at ht
    rw [ht,add_neg_cancel,mul_zero]
  have hp : X l * (signChange l p + p) = 0 := by
    apply ext_real
    intro z
    have hs : reflect l (fun i ↦ (z i : ℂ)) = fun i ↦ Complex.ofReal (reflect l z i) := by
      funext k
      by_cases hk : k = l <;> simp [reflect,hk]
    rw [map_mul,map_zero,map_add,eval_X,eval_signChange,hs]
    exact he z
  have ho := (mul_eq_zero.mp hp).resolve_left (MvPolynomial.X_ne_zero _)
  have ht := congrArg (eval (fun i ↦ (x i : ℂ))) ho
  have hu : reflect l (fun i ↦ (x i : ℂ)) = fun i ↦ (x i : ℂ) := by
    funext i
    by_cases hi : i = l <;> simp [reflect,hi,hx]
  rw [map_add,eval_signChange,hu,← two_mul,map_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

/-- The upper left minor at the singular end, as a polynomial in the
remaining variables. -/
def shorterMatrix (F : Matrix J J (MvPolynomial J ℂ)) : Matrix I I (MvPolynomial I ℂ) :=
  (F.submatrix Fin.castSucc Fin.castSucc).map restrictLast

theorem shorter_eval (F : Matrix J J (MvPolynomial J ℂ)) (x : I → ℝ) :
    matrixAt (shorterMatrix F) x =
      (matrixAt F (pad x)).submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  exact eval_restrictLast x (F i.castSucc j.castSucc)

theorem shortened_nonsingular {F : Matrix J J (MvPolynomial J ℂ)}
    (h : Transitions true a 0 (matrixAt F)) (ha : 0 < a)
    (hd : ∀ i j, (F i j).totalDegree ≤ 2*j.val+1)
    (hn : (shorterMatrix F).det ≠ 0) {x : J → ℝ} (hx : Antitone x) (he : x m = 0) :
    ((matrixAt F x).submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
  have ht := h.shorten ha (Fin.castSucc : I → J)
  have hs : Transitions true a a (matrixAt (shorterMatrix F)) := by
    rw [show matrixAt (shorterMatrix F) = _ from funext (shorter_eval F)]
    exact ht
  have ho : Antitone (x ∘ Fin.castSucc) :=
    fun i j hij ↦ hx (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hl : 0 ≤ (x ∘ Fin.castSucc) l := he ▸ hx (Fin.le_last (Fin.castSucc l))
  have hk := matrix_nonsingular hs ha
    (fun i j ↦ (degree_restrictLast _).trans (hd i.castSucc j.castSucc)) hn ho
    (fun _ ↦ ⟨hl,add_pos_of_pos_of_nonneg ha hl⟩)
  rw [shorter_eval,pad_eq he] at hk
  exact hk

end ClassicalFPP.ShiftedAlternant
