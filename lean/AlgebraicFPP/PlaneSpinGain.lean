import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCost

/-! Shifted compact norms on the two rows in the mixed case. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 570000
namespace ClassicalFPP.SectionSeven
open SectionFive (prefixSum weighted_sum_nonneg)

variable {r b m ε : ℕ}

/-- Excess over the squared norm of the spin weight. -/
def spinGain (ε : ℕ) (a : Fin r → ℕ) (i : Fin r) : ℤ :=
  (a i : ℤ) * (a i + 1 + 2 * ε + 4 * ((r : ℤ) - i.val - 1))

theorem spinGain_nonneg (a : Fin r → ℕ) (i : Fin r) : 0 ≤ spinGain ε a i := by
  unfold spinGain
  exact mul_nonneg (by omega) (by omega)

theorem SignedSpinRow.square {x : Fin r → ℂ} {a : Fin r → ℕ}
    (h : SignedSpinRow ε x a) (i : Fin r) :
    (shiftEntry ε x i).re ^ 2 =
      (1/2 + 2 * ((r : ℝ) - i.val - 1) + ε) ^ 2 + (spinGain ε a i : ℝ) := by
  have hx : |(x i).re| = (a i : ℝ) + 1/2 := by
    rcases h.2 i with he|⟨-, -, he⟩
    · rw [he]
      norm_num
      positivity
    rw [he,Complex.neg_re,abs_neg]
    norm_num
    positivity
  rw [← sq_abs, h.shiftEntry_abs, hx, Nat.cast_sub i.isLt]
  unfold spinGain
  push_cast
  ring

theorem spinGain_even (a : Fin r → ℕ) (i : Fin r) : spinGain 0 a i = evenExcess a i := by
  simp [spinGain,evenExcess]

theorem spinGain_odd {r b : ℕ} (hb : r ≤ b) (q : Fin b → ℕ) :
    ∑ i, oddExcess (b-r) (q ∘ Fin.castLE hb) i ≤ ∑ i, spinGain 1 q i := by
  let f := Fin.castLE hb
  have h : (∑ i, oddExcess (b-r) (q ∘ f) i) = ∑ i ∈ Finset.univ.image f, spinGain 1 q i := by
    rw [Finset.sum_image (Fin.castLE_injective hb).injOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [spinGain,oddExcess,Function.comp_apply,f,Fin.val_castLE,Nat.cast_sub hb]
    ring
  exact h.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ ↦ spinGain_nonneg q i))

theorem mixed_gain {r b : ℕ} (hb : r ≤ b)
    (a p : Fin r → ℕ) (q : Fin b → ℕ)
    (ha : Antitone a) (hmax : ∀ i, a i ≤ 2 * (b-r) + 2)
    (h : ∀ k, k ≤ r → prefixSum (fun i ↦ (a i : ℤ)) k ≤
      prefixSum (fun i ↦ (p i : ℤ) + q (Fin.castLE hb i)) k) :
    (∑ i, spinGain 0 a i) + ∑ i, spinGain 1 (0 : Fin b → ℕ) i ≤
      (∑ i, spinGain 0 p i) + ∑ i, spinGain 1 q i := by
  have hz (i : Fin b) : spinGain 1 (0 : Fin b → ℕ) i = 0 := by simp [spinGain]
  simp only [hz,Finset.sum_const_zero,add_zero,spinGain_even]
  exact (mixed_minimum a p (q ∘ Fin.castLE hb) ha hmax h).trans
    (add_le_add le_rfl (spinGain_odd hb q))

#print axioms mixed_gain
end ClassicalFPP.SectionSeven
