import SharedGK.Modules.Basic

/-! Opposite coordinates on a pair of rows. -/

noncomputable section
namespace ClassicalFPP.SectionEight
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

def opposite : J → J := Sum.swap

theorem opposite_twice : Function.Involutive (opposite (n := n)) := by
  rintro (i|i) <;> rfl

def side : J → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)

def diagonalEntries (x : Fin n → ℂ) : J → ℂ := Sum.elim x (-x)

theorem entries_opposite (x : Fin n → ℂ) (i : J) :
    diagonalEntries x (opposite i) = -diagonalEntries x i := by
  rcases i with i|i
  · rfl
  change x i = - -x i
  rw [neg_neg]

end ClassicalFPP.SectionEight
