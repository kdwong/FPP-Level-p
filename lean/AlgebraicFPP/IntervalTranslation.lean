import AlgebraicFPP.IntervalOrders

/-! The common translation on the unitary Levi factor.
The two row lengths enter symmetrically after the character
of the noncompact determinant has been subtracted. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFour (unitaryTopSite unitaryBottomSite)
set_option autoImplicit false
set_option maxHeartbeats 320000

namespace ClassicalFPP.SectionSix

variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b}
  {x : Fin a → ℝ} {y : Fin b → ℝ} {r : Fin p ↪o Fin a} {r' : Fin q ↪o Fin b}
  {w : UnitaryWeight p q} {u : ℝ}

/-- Translation left on a positive chain after the noncompact
determinant character has been removed. -/
def intervalTranslation (x : Fin a → ℝ) (y : Fin b → ℝ)
    (ε δ p q : ℕ) (u t : ℝ) : ℝ :=
  u + t - (2 * ((planesBelow x : ℝ) + planesBelow y) +
    ((p : ℝ) + q - 1) + ε + δ)

theorem intervalTranslation_swap (x : Fin a → ℝ) (y : Fin b → ℝ)
    (ε δ p q : ℕ) (u t : ℝ) :
    intervalTranslation y x δ ε q p u t = intervalTranslation x y ε δ p q u t := by
  unfold intervalTranslation
  ring

private theorem interval_translation (R : IntervalRow x r) (y : Fin b → ℝ)
    (δ q : ℕ) (t : ℝ) (i : Fin p) (v : ℝ)
    (hs : (site α ε (r i) : ℝ) = v + p - 1 - 2 * i.val + u) :
    ((α (r i) : ℝ) + t) - ((δ : ℝ) + 2 * planesBelow y + q) =
      v + intervalTranslation x y ε δ p q u t := by
  rw [site,R.below,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show i.val + 1 ≤ p from i.isLt),Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat] at hs
  unfold intervalTranslation
  linarith only [hs]

theorem IntervalRow.top_translation (R : IntervalRow x r) (y : Fin b → ℝ)
    (δ : ℕ) (t : ℝ) (hs : ∀ i, (site α ε (r i) : ℝ) = unitaryTopSite w i + u)
    (i : Fin p) :
    ((α (r i) : ℝ) + t) - ((δ : ℝ) + 2 * planesBelow y + q) =
      w.top i + intervalTranslation x y ε δ p q u t :=
  interval_translation R y δ q t i (w.top i) (hs i)

theorem IntervalRow.bottom_translation (S : IntervalRow y r') (x : Fin a → ℝ)
    (ε : ℕ) (t : ℝ) (hs : ∀ j, (site β δ (r' j) : ℝ) = unitaryBottomSite w j + u)
    (j : Fin q) :
    ((β (r' j) : ℝ) + t) - ((ε : ℝ) + 2 * planesBelow x + p) =
      w.bottom j + intervalTranslation x y ε δ p q u t := by
  rw [← intervalTranslation_swap]
  exact interval_translation S x ε p t j (w.bottom j) (hs j)

end ClassicalFPP.SectionSix
