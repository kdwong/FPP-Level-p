import ClassicalFPP.ShiftedAlternantBoundary

/-! After setting the final exponent to zero, the end parameter on the
remaining planes is the adjacent shift. -/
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
  {A : (Fin (n+2) → ℝ) → Matrix (Fin (n+2)) κ ℂ}

theorem Transitions.shortened_end (h : Transitions true a 0 A) (ha : 0 < a)
    (x : I → ℝ) (hx : 0 < x l) :
    (∀ k : I, k ≠ l → A (pad (reflect l x)) k.castSucc = A (pad x) k.castSucc) ∧
    ∀ j, ((a:ℂ) + x l) * A (pad (reflect l x)) (Fin.castSucc l) j =
      ((a:ℂ) - x l) * A (pad x) (Fin.castSucc l) j := by
  let i := Fin.castSucc l
  let e := Equiv.swap i m
  let y := pad x
  let z := y ∘ e
  let v := reflect m z
  have hi : i ≠ m := (Fin.castSucc_lt_last _).ne
  have h₁ : e i = m := Equiv.swap_apply_left _ _
  have h₂ : e m = i := Equiv.swap_apply_right _ _
  have hy : y i = x l := pad_cast _ _
  have hy' : y m = 0 := pad_last _
  have hz : z m = x l := by rw [show z m = y (e m) from rfl,h₂,hy]
  have hv : v i = 0 := by
    change (if i = m then -y (e i) else y (e i)) = 0
    rw [if_neg hi,h₁,hy']
  have hv' : v m = -x l := by simp [v,reflect,hz]
  have hf : v ∘ e = pad (reflect l x) := pad_reflect x
  have hle : y m < y i := by rw [hy',hy]; exact hx
  have hge : v m < v i := by rw [hv',hv]; exact neg_neg_of_pos hx
  obtain ⟨ho,hs⟩ := h.terminal rfl z (hz.symm ▸ hx)
  constructor
  · intro k hk
    have he : k.castSucc ≠ i := by simpa [i] using hk
    have hg : k.castSucc ≠ m := (Fin.castSucc_lt_last _).ne
    rw [← hf]
    exact (h.spectator ha v l hge _ he hg).trans
      ((ho _ hg).trans (h.spectator ha y l hle _ he hg))
  intro j
  have hb (k : J) : ((a:ℂ) + x l) * A z k j =
      a * A y k j + (x l : ℂ) * A y (e k) j := by
    have hh : ((a:ℂ) + ((y i : ℂ) - y m)) * A z k j =
        a * A y k j + ((y i : ℂ) - y m) * A y (e k) j :=
      h.exchange y l hle k j
    simpa only [hy,hy',Complex.ofReal_zero,sub_zero] using hh
  have hw : A v m j = - A z m j := by
    have hh : ((0:ℂ) + z m) * A v m j = ((0:ℂ) - z m) * A z m j := by
      simpa only [Complex.ofReal_zero] using hs j
    rw [zero_add,zero_sub,neg_mul,← mul_neg] at hh
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by rw [hz]; exact hx.ne')) hh
  have hp : ((a:ℂ) + ((v i : ℂ) - v m)) * A (v ∘ e) i j =
      a * A v i j + ((v i : ℂ) - v m) * A v (e i) j := h.exchange v l hge i j
  rw [hv,hv',Complex.ofReal_zero,Complex.ofReal_neg,zero_sub,neg_neg,h₁,hw] at hp
  have hu : A v i = A z i := ho _ hi
  rw [hu,hf] at hp
  have hn : (a:ℂ) + x l ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos ha hx).ne'
  have hbi := hb i
  have hbm := hb m
  rw [h₁] at hbi
  rw [h₂] at hbm
  exact two_exchanges hn hbi hbm hp

/-- Delete the last row after specialization at zero and restrict to
any family of columns. The new end shift equals $a$. -/
theorem Transitions.shorten (h : Transitions true a 0 A) (ha : 0 < a)
    {τ : Type} (cols : τ → κ) :
    Transitions true a a (fun x : I → ℝ ↦ (A (pad x)).submatrix Fin.castSucc cols) := by
  constructor
  · intro x i hi e u k j
    let d := Equiv.swap i.castSucc.castSucc i.succ.castSucc
    have ht : pad x i.succ.castSucc < pad x i.castSucc.castSucc := by
      simpa only [pad_cast] using hi
    have he := h.exchange (pad x) i.castSucc ht k.castSucc (cols j)
    change ((a:ℂ) + (Complex.ofReal (pad x i.castSucc.castSucc) - Complex.ofReal (pad x i.succ.castSucc))) *
        A (pad x ∘ d) k.castSucc (cols j) =
      a * A (pad x) k.castSucc (cols j) +
      (Complex.ofReal (pad x i.castSucc.castSucc) - Complex.ofReal (pad x i.succ.castSucc)) *
        A (pad x) (d k.castSucc) (cols j) at he
    unfold d at he
    rw [pad_cast,pad_cast,pad_swap,cast_swap] at he
    exact he
  intro _ x hx
  obtain ⟨hk,hj⟩ := h.shortened_end ha x hx
  exact ⟨fun k hne ↦ funext fun j ↦ congrFun (hk k hne) (cols j), fun j ↦ hj (cols j)⟩

end ClassicalFPP.ShiftedAlternant
