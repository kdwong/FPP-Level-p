import AlgebraicFPP.SphericalExchange

/-! The ordinary normalization for the exchange of two quaternionic
planes. All indices of the ordered list begin at zero. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine SectionNine.Descent
set_option autoImplicit false
set_option maxHeartbeats 510000
variable {r : ℕ}
local notation "I" => Fin (r+1)

/-- The split part of the inducing character, including the
half-sum of positive restricted roots. -/
def splitExponent (δ : ℕ) (x : I → ℝ) (v : I → ℂ) : ℂ :=
  ∑ j, ((2 * x j + 4 * ((r:ℝ)-j.val) + 1 + 2 * δ : ℝ) : ℂ) * v j

/-- The same exponent before adding the type A half-sum. -/
def exchangeParameter (δ : ℕ) (x : I → ℝ) (j : I) : ℝ :=
  2 * x j + 2 * r + 1 + 2 * δ

theorem exchange_normalization (δ : ℕ) (x : I → ℝ) (σ : Equiv.Perm (I)) (v : I → ℂ) :
    normalizedExponent (Fintype.card (Fin 4)) (exchangeParameter δ x) σ v =
      splitExponent δ (x ∘ σ) v := by
  unfold normalizedExponent splitExponent
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.comp_apply,exchangeParameter,Fintype.card_fin]
  refine congrArg (fun z : ℝ ↦ (z:ℂ) * v j) ?_
  push_cast
  ring

theorem source_normalization (δ : ℕ) (x : I → ℝ) (i : Fin r) (v : I → ℂ) :
    normalizedExponent (Fintype.card (Fin 4)) (exchangeParameter δ x) (exchange (adjacent i) i) v =
      splitExponent δ x v := by
  rw [exchange_normalization]
  have he : x ∘ exchange (adjacent i) i = x := by
    funext j
    exact congrArg x (adjacent_involutive i j)
  rw [he]

theorem exchange_polar (δ : ℕ) (x : I → ℝ) (i : Fin r) :
    polarExponent (Fintype.card (Fin 4)) (exchangeParameter δ x) (adjacent i) i =
      x i.castSucc - x i.succ - 2 := by
  rw [polarExponent,Fintype.card_fin,exchangeParameter,exchangeParameter]
  simp only [adjacent,Equiv.swap_apply_right,Equiv.swap_apply_left]
  push_cast
  ring

theorem exchange_regular (δ : ℕ) (x : I → ℝ) (i : Fin r) (h : x i.succ < x i.castSucc) :
    0 < polarExponent (Fintype.card (Fin 4)) (exchangeParameter δ x) (adjacent i) i +
      Fintype.card (Fin 4) := by
  rw [exchange_polar,Fintype.card_fin]
  push_cast
  linarith

end ClassicalFPP.SectionEight
