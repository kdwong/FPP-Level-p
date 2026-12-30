import ClassicalFPP.SectionNineComplexRows
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! The signed orthogonal rule of Okada, Remark 3.5. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP.SectionNine
namespace Rows

variable {n : ℕ}


def DominantD (μ : Fin (n+1) → ℤ) : Prop := ∀ i j, i < j → |μ j| ≤ μ i

def Interlaces (μ ξ : Fin (n+1) → ℤ) : Prop :=
  (∀ i, ξ i ≤ μ i) ∧ ∀ i j, i < j → μ j ≤ ξ i

structure SignedTwoBoxes (μ τ ξ : Fin (n+1) → ℤ) : Prop where
  source : DominantD μ
  target : DominantD τ
  middle : DominantD ξ
  first : Interlaces μ ξ
  second : Interlaces τ ξ
  count : (∑ i, (μ i - ξ i)) + ∑ i, (τ i - ξ i) = 2
  boundary : ξ (Fin.last n) = μ (Fin.last n) ∨ ξ (Fin.last n) = τ (Fin.last n)

def plusRows (μ : Fin (n+1) → ℕ) (k : Fin (n+1)) : ℤ := μ k

def negative (μ : Fin (n+1) → ℕ) (k : Fin (n+1)) : ℤ :=
  if k = Fin.last n then -(μ k : ℤ) else μ k

variable {μ τ ξ : Fin (n+1) → ℕ} {i j : Fin (n+1)}

theorem positive_dominant (h : Antitone μ) : DominantD (plusRows μ) := by
  intro a b hab
  unfold plusRows
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast h hab.le

theorem negative_dominant (h : Antitone μ) : DominantD (negative μ) := by
  intro a b hab
  have ha : a ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hab (Fin.le_last b))
  simp only [negative, if_neg ha]
  split <;> simp [abs_of_nonneg (Int.natCast_nonneg _)] <;> exact h hab.le

theorem counts (h : Horizontal μ ξ) :
    ∑ i, (plusRows μ i - plusRows ξ i) = (size μ ξ : ℤ) := by
  simp only [size, Nat.cast_sum, plusRows]
  exact Finset.sum_congr rfl fun k _ ↦ (Nat.cast_sub (h.1 k)).symm

theorem positive_interlaces (h : Horizontal μ ξ) : Interlaces (plusRows μ) (plusRows ξ) :=
  ⟨fun a ↦ Int.ofNat_le.mpr (h.1 a),fun a b hab ↦ Int.ofNat_le.mpr (h.2 a b hab)⟩

theorem Block.signed (h : Block μ i j) :
    SignedTwoBoxes (plusRows μ) (plusRows (move μ i j)) (plusRows (meet μ (move μ i j))) := by
  refine ⟨positive_dominant h.order,positive_dominant h.dominant,
    positive_dominant (meet_anti h.order h.dominant),
    positive_interlaces h.interlace.1, positive_interlaces h.interlace.2,?_,?_⟩
  · rw [counts h.interlace.1, counts h.interlace.2, h.lengths.1, h.lengths.2]
    decide
  simpa [plusRows] using meet_entry μ (move μ i j) (Fin.last n)

end Rows
end ClassicalFPP.SectionNine
