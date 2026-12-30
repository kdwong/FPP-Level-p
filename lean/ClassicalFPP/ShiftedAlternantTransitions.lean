import ClassicalFPP.ShiftedAlternantRows
import ClassicalFPP.ShiftedAlternantSign

/-! The transformation laws on the multiplicity space and on its determinant. -/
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

/-- Row transformations of a matrix of coefficients on ordered planes.
The transformations are only required when the corresponding real
root is strictly positive. -/
structure Transitions {κ : Type} (b : Bool) (a c : ℝ)
    (A : (I → ℝ) → Matrix I κ ℂ) : Prop where
  exchange : ∀ (x : I → ℝ) (i : Fin n), x i.succ < x i.castSucc →
    let e := Equiv.swap i.castSucc i.succ
    let u : ℂ := (x i.castSucc : ℂ) - x i.succ
    ∀ k j, (a + u) * A (x ∘ e) k j = a * A x k j + u * A x (e k) j
  terminal : b = true → ∀ (x : I → ℝ), 0 < x l →
    (∀ k, k ≠ l → A (reflect l x) k = A x k) ∧
    ∀ j, ((c:ℂ) + x l) * A (reflect l x) l j = ((c:ℂ) - x l) * A x l j

variable {b : Bool} {a c : ℝ} {A : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℂ}

theorem Transitions.det_exchange_of_lt (h : Transitions b a c A) (ha : 0 < a)
    (x : I → ℝ) (i : Fin n) (hi : x i.succ < x i.castSucc) :
    ((a:ℂ) + ((x i.castSucc : ℂ) - x i.succ)) *
      (A (x ∘ Equiv.swap i.castSucc i.succ)).det =
    ((a:ℂ) - ((x i.castSucc : ℂ) - x i.succ)) * (A x).det := by
  let u := (x i.castSucc : ℂ) - x i.succ
  let e := Equiv.swap i.castSucc i.succ
  have hn : (a:ℂ) + u ≠ 0 := by
    simpa only [u,Complex.ofReal_add,Complex.ofReal_sub] using
      Complex.ofReal_ne_zero.mpr (add_pos ha (sub_pos.mpr hi)).ne'
  have hf := h.exchange x i hi
  change ∀ k j, ((a:ℂ) + u) * A (x ∘ e) k j =
    a * A x k j + u * A x (e k) j at hf
  refine det_exchange (i := i.castSucc) (j := i.succ) (u := u) Fin.castSucc_lt_succ.ne ?_ ?_ ?_
  · intro k hk hl
    funext j
    have he := hf k j
    rw [show e k = k from Equiv.swap_apply_of_ne_of_ne hk hl,← add_mul] at he
    exact mul_left_cancel₀ hn he
  · funext j
    simp only [Pi.add_apply]
    apply mul_left_cancel₀ hn
    rw [mul_add,hf,hf,show e i.succ = i.castSucc from Equiv.swap_apply_right _ _,
      show e i.castSucc = i.succ from Equiv.swap_apply_left _ _]
    ring
  funext j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  change ((a:ℂ)+u) * A (x ∘ e) i.castSucc j =
    ((a:ℂ)-u)*A x i.castSucc j + u * (A x i.succ j + A x i.castSucc j)
  rw [hf,show e i.castSucc = i.succ from Equiv.swap_apply_left _ _]
  ring

theorem Transitions.det_end_of_pos (h : Transitions true a c A)
    (x : I → ℝ) (hx : 0 < x l) :
    ((c:ℂ) + x l) * (A (reflect l x)).det = ((c:ℂ) - x l) * (A x).det := by
  obtain ⟨ht,hj⟩ := h.terminal rfl x hx
  exact det_terminal ht (funext hj)

end ClassicalFPP.ShiftedAlternant
