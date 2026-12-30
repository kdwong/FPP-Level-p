import ClassicalFPP.ShiftedAlternantTransitions
import ClassicalFPP.ShiftedAlternantRestriction

/-! Exchange of two adjacent coordinates and restriction at zero. -/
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

theorem cast_swap (i k : I) (j : I) :
    Equiv.swap i.castSucc k.castSucc j.castSucc = (Equiv.swap i k j).castSucc := by
  by_cases hi : j = i
  · simp [hi]
  by_cases hk : j = k
  · simp [hk]
  rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hi) (by simpa using hk),
    Equiv.swap_apply_of_ne_of_ne hi hk]

theorem pad_swap (x : I → ℝ) (i j : I) :
    pad x ∘ Equiv.swap i.castSucc j.castSucc = pad (x ∘ Equiv.swap i j) := by
  funext k
  refine Fin.lastCases ?_ (fun t ↦ ?_) k
  · have hi : m ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    have hj : m ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj,pad_last,pad_last]
  simp [cast_swap]

/-- The last sign change on the shorter row is obtained by exchange,
sign change of the final entry, and a second exchange. -/
theorem pad_reflect (x : I → ℝ) :
    reflect m (pad x ∘ Equiv.swap ((Fin.castSucc l)) m) ∘ Equiv.swap ((Fin.castSucc l)) m =
      pad (reflect l x) := by
  have hl : (Fin.castSucc l) ≠ m := (Fin.castSucc_lt_last _).ne
  funext k
  refine Fin.lastCases ?_ (fun t ↦ ?_) k
  · simp [reflect,hl]
  by_cases ht : t = l
  · simp [ht,reflect]
  have h₁ : t.castSucc ≠ (Fin.castSucc l) := by simpa using ht
  have h₂ : t.castSucc ≠ m := (Fin.castSucc_lt_last _).ne
  simp [reflect,Equiv.swap_apply_of_ne_of_ne h₁ h₂,h₂,ht]

variable {κ : Type} {a c : ℝ}
  {A : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) κ ℂ}

theorem Transitions.spectator {b : Bool} (h : Transitions b a c A) (ha : 0 < a)
    (x : I → ℝ) (i : Fin n) (hi : x i.succ < x i.castSucc)
    (k : I) (hk : k ≠ i.castSucc) (hk' : k ≠ i.succ) :
    A (x ∘ Equiv.swap i.castSucc i.succ) k = A x k := by
  funext j
  have he := h.exchange x i hi k j
  rw [Equiv.swap_apply_of_ne_of_ne hk hk',← add_mul] at he
  apply mul_left_cancel₀ _ he
  simpa only [Complex.ofReal_add,Complex.ofReal_sub] using
    Complex.ofReal_ne_zero.mpr (add_pos ha (sub_pos.mpr hi)).ne'

/-- On a pair of planes the two exchanges with an intervening
sign change act diagonally. -/
theorem two_exchanges {a u A B C D E : ℂ} (hn : a + u ≠ 0)
    (hc : (a+u)*C = a*A + u*B) (hd : (a+u)*D = a*B + u*A)
    (he : (a+u)*E = a*C + u*(-D)) : (a+u)*E = (a-u)*A := by
  apply mul_left_cancel₀ hn
  linear_combination (a+u)*he + a*hc - u*hd

end ClassicalFPP.ShiftedAlternant
