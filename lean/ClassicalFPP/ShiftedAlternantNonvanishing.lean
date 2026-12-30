import ClassicalFPP.ShiftedAlternantDegreeBound
import ClassicalFPP.ShiftedAlternantProductSign
import ClassicalFPP.ShiftedAlternantUniqueness

/-! Nonvanishing on the closed dominant chamber, including repeated coordinates. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "Poly" => MvPolynomial I ℂ

variable {b : Bool}

theorem map_product {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (b : Bool) (a c : R) (x : I → R) :
    f (product b a c x) = product b (f a) (f c) (fun i ↦ f (x i)) := by
  unfold product
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp only [factor]
  split_ifs <;> simp

theorem eval_polynomial (a c : ℂ) (x : I → ℂ) :
    eval x (polynomial n b a c) = product b a c x := by
  unfold polynomial
  rw [map_product,eval_C,eval_C]
  simp only [eval_X]

theorem polynomial_equations (m : ℕ) (b : Bool) (a c : ℂ) :
    Equations b a c (polynomial m b a c) := by
  apply equations_of_real
  · intro i x
    rw [eval_polynomial,eval_polynomial]
    exact product_exchange b a c (fun k ↦ (x k : ℂ)) i
  intro hb x
  subst b
  have he : (fun k ↦ Complex.ofReal (reflect (Fin.last m) x k)) =
      reflect (Fin.last m) (fun k ↦ (x k : ℂ)) := by
    funext i
    by_cases hi : i = Fin.last m <;> simp [reflect,hi]
  rw [eval_polynomial,eval_polynomial,he]
  exact product_end a c (fun k ↦ (x k : ℂ))

variable {a c : ℝ} {x : Fin (n+1) → ℝ}

/-- A positive difference shift allows arbitrary equalities among
consecutive coordinates. In the signed case the end factor must be positive. -/
theorem product_pos (ha : 0 < a) (hx : Antitone x)
    (he : b = true → 0 ≤ x (Fin.last n) ∧ 0 < c + x (Fin.last n)) :
    0 < product b a c x := by
  refine Finset.prod_pos fun p _ ↦ ?_
  unfold factor
  split
  next h => exact add_pos_of_pos_of_nonneg ha (sub_nonneg.mpr (hx h.le))
  split
  next h =>
    obtain ⟨ht,hc⟩ := he h
    have hk := hx (Fin.le_last p.1)
    have hl := hx (Fin.le_last p.2)
    split <;> linarith
  exact zero_lt_one

/-- A nonzero polynomial of degree at most the size of the staircase
satisfying the shifted equations cannot vanish on this chamber. -/
theorem nonvanishing {F : Poly} (h : Equations b a c F)
    (hd : F.totalDegree ≤ size (staircase n b)) (hn : F ≠ 0)
    (ha : 0 < a) (hx : Antitone x)
    (he : b = true → 0 ≤ x (Fin.last n) ∧ 0 < c + x (Fin.last n)) :
    eval (fun i ↦ (x i : ℂ)) F ≠ 0 := by
  apply h.eval_ne_zero (polynomial_equations n b a c) hd (polynomial_degree n b a c) hn
  rw [eval_polynomial]
  have hp : (↑(product b a c x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (product_pos ha hx he).ne'
  rw [show (↑(product b a c x) : ℂ) = product b (a : ℂ) c (fun i ↦ (x i : ℂ)) from
    map_product Complex.ofRealHom b a c x] at hp
  exact hp

end ClassicalFPP.ShiftedAlternant
