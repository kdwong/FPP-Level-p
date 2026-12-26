import ClassicalFPP.SectionSevenChamber
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The signed subset inequalities for type D and the equality case
on all axes. The sign of the last coordinate is retained. -/

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSeven
variable {n : ℕ}

def initialAxes (n k : ℕ) := (Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < k

@[simp] theorem mem_initialAxes {k : ℕ} {i : Fin n} : i ∈ initialAxes n k ↔ i.val < k := by
  simp [initialAxes]

theorem initialAxes_card {k : ℕ} (h : k ≤ n) : (initialAxes n k).card = k := by
  rw [initialAxes, Fin.card_filter_val_lt, min_eq_right h]

@[simp] theorem initialAxes_self : initialAxes n n = Finset.univ := by
  ext i; simp

def orientation (w : Fin n → ℤ) (i : Fin n) : ℤ := if w i < 0 then -1 else 1

theorem orientation_abs (w : Fin n → ℤ) (i : Fin n) : |orientation w i| = 1 := by
  unfold orientation
  split <;> simp

theorem orientation_mul (w : Fin n → ℤ) (i : Fin n) : orientation w i * w i = |w i| := by
  unfold orientation
  split
  · rename_i h
    rw [abs_of_neg h, neg_one_mul]
  rename_i h
  rw [abs_of_nonneg (not_lt.mp h), one_mul]

variable {u lam w : Fin n → ℤ} {W : (Fin n → ℤ) → Prop}

theorem DDominant.initial (hd : DDominant u)
    (i : Fin n) (hi : u i ≠ 0) : (i.val : ℤ) < ∑ k, |u k| := by
  have lower (k : Fin n) (hk : k ∈ initialAxes n (i.val + 1)) : 1 ≤ |u k| := by
    rw [abs_eq_max_neg]
    rw [mem_initialAxes] at hk
    rcases (show k ≤ i by omega).eq_or_lt with rfl | h
    · omega
    have h₁ := hd k i h 1 (.inl rfl)
    have h₂ := hd k i h (-1) (.inr rfl)
    omega
  have h : ∑ _k ∈ initialAxes n (i.val + 1), (1 : ℤ) ≤ ∑ k, |u k| := by
    exact (Finset.sum_le_sum lower).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _))
  simp [initialAxes_card (show i.val + 1 ≤ n from i.isLt)] at h
  omega

namespace Diagram
variable (D : Diagram lam W) (hw : W w)
include D hw

/-- Bound for an arbitrary set of axes, with arbitrary signs
chosen independently before passing to the dominant chamber. -/
theorem subset (hl : ∀ i, 0 ≤ lam i) (A : Finset (Fin n)) :
    ∑ i ∈ A, |w i| ≤ ∑ i ∈ initialAxes n A.card, lam i := by
  let t := fun i ↦ if i ∈ A then orientation w i else 0
  have bound (i) : |t i| ≤ 1 := by
    dsimp [t]; split <;> simp [orientation_abs]
  have len : ∑ i, |t i| = (A.card : ℤ) := by
    have h (i) : |t i| = if i ∈ A then (1 : ℤ) else 0 := by
      dsimp [t]; split <;> simp [orientation_abs]
    simp [h]
  have pair : pairing t w = ∑ i ∈ A, |w i| := by
    simp [pairing, t, ite_mul, orientation_mul]
  obtain ⟨z, hd, hz, hc, _, he⟩ := D.dominant_translate hw t bound
  rw [len] at hc
  rw [← pair]
  apply he.trans
  rw [pairing, initialAxes, Finset.sum_filter]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  split
  · exact (mul_le_of_le_one_left (hl i) (le_trans (le_abs_self _) (hz i)))
  rename_i hi
  have h : z i = 0 := by
    by_contra h
    have := hd.initial i h
    omega
  rw [h, zero_mul]

/-- At full saturation no odd sign change is possible. -/
theorem even_of_saturated (hl : ∀ i, 0 < lam i)
    (he : ∑ i, lam i ≤ ∑ i, |w i|) :
    ∏ i, orientation w i = 1 := by
  obtain ⟨z, _, hz, _, hp, h⟩ := D.dominant_translate hw (orientation w)
    (fun i ↦ (orientation_abs w i).le)
  simp only [pairing, orientation_mul] at h
  have le (i) (_ : i ∈ Finset.univ) : z i * lam i ≤ lam i :=
    mul_le_of_le_one_left (hl i).le ((le_abs_self _).trans (hz i))
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp
    ((Finset.sum_le_sum le).antisymm (he.trans h))
  rw [← hp]
  refine Finset.prod_eq_one (fun i hi ↦ ?_)
  apply mul_right_cancel₀ (hl i).ne'
  rw [one_mul, eq i hi]

end Diagram
end ClassicalFPP.SectionSeven
