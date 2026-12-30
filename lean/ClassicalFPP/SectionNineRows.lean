import SharedGK.Modules.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.SplitIfs

/-! Sufficient partition conditions in Okada, Corollary 3.3, for the
second symmetric power, with the equality clause on the first two columns. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP.SectionNine
namespace Rows
variable {n N : ℕ} {μ τ ξ : Fin n → ℕ} {i j : Fin n}

/-- Height of the $k$-th column, with columns indexed from one. -/
def column (μ : Fin n → ℕ) (k : ℕ) := (Finset.univ.filter (fun i ↦ k ≤ μ i)).card

def Admissible (N : ℕ) (μ : Fin n → ℕ) : Prop :=
  Antitone μ ∧ column μ 1 + column μ 2 ≤ N

def Horizontal (μ ξ : Fin n → ℕ) : Prop :=
  (∀ i, ξ i ≤ μ i) ∧ ∀ i j, i < j → μ j ≤ ξ i

def size (μ ξ : Fin n → ℕ) := ∑ i, (μ i - ξ i)

/-- The part of the rule with two boxes and no trace contraction.
At equality we use the alternative in which the lengths agree. -/
structure TwoBoxes (N : ℕ) (μ τ ξ : Fin n → ℕ) : Prop where
  source : Admissible N μ
  target : Admissible N τ
  different : τ ≠ μ
  middle : Antitone ξ
  first : Horizontal μ ξ
  second : Horizontal τ ξ
  count : size μ ξ + size τ ξ = 2
  boundary : column μ 1 + column μ 2 = N →
    column τ 1 = column μ 1 → column τ 2 = column μ 2 →
      column ξ 1 = column μ 1 ∧
        ∀ i : Fin n, i.val + 1 = column μ 1 → ξ i = μ i ∨ ξ i = τ i

/-- An entire block of at least two equal rows. -/
structure Block (μ : Fin n → ℕ) (i j : Fin n) : Prop where
  order : Antitone μ
  lt : i < j
  same : μ i = μ j
  positive : 0 < μ j
  before (k : Fin n) : k < i → μ i < μ k
  after (k : Fin n) : j < k → μ k < μ j

def move (μ : Fin n → ℕ) (i j : Fin n) (k : Fin n) :=
  if k = i then μ k + 1 else if k = j then μ k - 1 else μ k

def meet (μ τ : Fin n → ℕ) (k : Fin n) := min (μ k) (τ k)

theorem meet_anti (hμ : Antitone μ) (hτ : Antitone τ) : Antitone (meet μ τ) :=
  fun _ _ h ↦ min_le_min (hμ h) (hτ h)

theorem meet_entry (μ τ : Fin n → ℕ) (k : Fin n) :
    meet μ τ k = μ k ∨ meet μ τ k = τ k := by
  rcases le_total (μ k) (τ k) with h|h
  · exact Or.inl (min_eq_left h)
  exact Or.inr (min_eq_right h)

namespace Block
variable (h : Block μ i j)

include h in
theorem dominant : Antitone (move μ i j) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl|hlt
  · exact le_rfl
  have ho := h.order hlt.le
  have hi : b = i → μ b < μ a := by rintro rfl; exact h.before _ hlt
  have hj : a = j → μ b < μ a := by rintro rfl; exact h.after _ hlt
  have := h.lt
  unfold move
  split_ifs <;> omega

include h in
theorem interlace :
    Horizontal μ (meet μ (move μ i j)) ∧ Horizontal (move μ i j) (meet μ (move μ i j)) := by
  refine ⟨⟨fun k ↦ min_le_left _ _,?_⟩,⟨fun k ↦ min_le_right _ _,?_⟩⟩
  · intro a b hab
    apply le_min (h.order hab.le)
    have hj : a = j → μ b < μ a := by rintro rfl; exact h.after _ hab
    have := h.order hab.le
    unfold move
    split_ifs <;> omega
  intro a b hab
  refine le_min ?_ (h.dominant hab.le)
  have hi : b = i → μ b < μ a := by rintro rfl; exact h.before _ hab
  have := h.order hab.le
  unfold move
  split_ifs <;> omega

include h in
theorem lengths :
    size μ (meet μ (move μ i j)) = 1 ∧
    size (move μ i j) (meet μ (move μ i j)) = 1 := by
  have he (k : Fin n) : μ k - meet μ (move μ i j) k = if k = j then 1 else 0 := by
    have := h.lt
    have hp := h.positive
    unfold meet move
    split_ifs <;> subst_vars <;> omega
  have hf (k : Fin n) : move μ i j k - meet μ (move μ i j) k = if k = i then 1 else 0 := by
    unfold meet move
    split_ifs <;> omega
  simp [size,he,hf]

end Block
end Rows
end ClassicalFPP.SectionNine
