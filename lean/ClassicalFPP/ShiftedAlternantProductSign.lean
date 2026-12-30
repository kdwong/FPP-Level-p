import ClassicalFPP.ShiftedAlternantProduct
import ClassicalFPP.ShiftedAlternantSign

/-! The last sign change interchanges the sum and difference factors. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ} {R : Type} [CommRing R]
local notation "I" => Fin (n+1)

private def endPair (p : I × I) : I × I :=
  if p.1 = Fin.last n ∨ p.2 = Fin.last n then p.swap else p

private theorem endPair_involutive : Function.Involutive (endPair (n := n)) := by
  rintro ⟨k,l⟩
  by_cases hk : k = Fin.last n <;> by_cases hl : l = Fin.last n <;>
    simp [endPair,hk,hl]

theorem product_end (a c : R) (x : I → R) :
    (c + x (Fin.last n)) * product true a c (reflect (Fin.last n) x) =
      (c - x (Fin.last n)) * product true a c x := by
  let m := Fin.last n
  let y := reflect m x
  have hy : y m = -x m := by simp [y,reflect]
  have hz (i : I) (hi : i ≠ m) : y i = x i := by simp [y,reflect,hi]
  let e := (endPair_involutive (n := n)).toPerm
  have he : e (m,m) = (m,m) := by
    change endPair (m,m) = (m,m)
    simp [endPair,m]
  have hf : ∀ p : I × I, p ≠ (m,m) →
      factor true a c x p = factor true a c y (e p) := by
    rintro ⟨k,l⟩ h
    change factor true a c x (k,l) = factor true a c y (endPair (k,l))
    by_cases hk : k = m
    · subst k
      have hl : l ≠ m := by intro heq; exact h (by rw [heq])
      have hlt : l < m := lt_of_le_of_ne (Fin.le_last l) hl
      rw [show endPair (m,l) = (l,m) by simp [endPair,m]]
      simp [factor,hlt,hlt.not_gt,hl.symm,hy,hz l hl,add_comm]
    by_cases hl : l = m
    · subst l
      have hlt : k < m := lt_of_le_of_ne (Fin.le_last k) hk
      rw [show endPair (k,m) = (m,k) by simp [endPair,m]]
      simp [factor,hlt,hlt.not_gt,Ne.symm hk,hy,hz k hk,sub_eq_add_neg,add_comm]
    rw [show endPair (k,l) = (k,l) by simpa [endPair] using
      (show (if k = m ∨ l = m then (l,k) else (k,l)) = (k,l) by simp [hk,hl])]
    simp only [factor,hz k hk,hz l hl]
  have ht := product_change (factor true a c x) (factor true a c y) e (m,m) hf
  rw [he] at ht
  have hm (z : I → R) : factor true a c z (m,m) = c + z m := by simp [factor]
  rw [hm,hm,hy,← sub_eq_add_neg] at ht
  exact ht

end ClassicalFPP.ShiftedAlternant
