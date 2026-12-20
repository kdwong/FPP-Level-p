import ClassicalFPP.SectionFourLemma47Weights
import ClassicalFPP.SectionFourLemma47StandardModule

/-! Comparison of the two orderings of the axes of the enlarged datum. -/

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {R j b m : ℕ}
local notation "C" => EnlargedCompactWeight.Coordinates R j b m
local notation "J" => Lemma47SplitBlock R j b
local notation "X" => Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b)

/-- The product weight coordinates, ordered by their split blocks. -/
def lemma47ProductAxes : C ≃ X where
  toFun
    | .inl (.inl i) => .inr ⟨.inl i, 0⟩
    | .inl (.inr i) => .inr ⟨.inl i, 1⟩
    | .inr (.inl (.inl i)) => .inr ⟨.inr (.inl i), 0⟩
    | .inr (.inl (.inr i)) => .inr ⟨.inr (.inr i), 0⟩
    | .inr (.inr i) => .inl i
  invFun
    | .inl i => .inr (.inr i)
    | .inr ⟨.inl i, u⟩ => if u = 0 then .inl (.inl i) else .inl (.inr i)
    | .inr ⟨.inr (.inl i), _⟩ => .inr (.inl (.inl i))
    | .inr ⟨.inr (.inr i), _⟩ => .inr (.inl (.inr i))
  left_inv := by
    rintro ((i | i) | ((i | i) | i)) <;> simp
  right_inv := by
    rintro (i | ⟨i, u⟩)
    · rfl
    · rcases i with i | i | i
      · fin_cases u <;> simp
      · have h : u = 0 := Subsingleton.elim _ _
        subst u
        rfl
      · have h : u = 0 := Subsingleton.elim _ _
        subst u
        rfl

/-- The block weight obtained from an integer row in the ambient frame. -/
def lemma47ProductWeight {n : ℕ} (e : X ≃ Fin n) (β : Fin n → ℤ) :
    EnlargedCompactWeight R j b m where
  upper i := β (e (.inr ⟨.inl i, 0⟩))
  lower i := β (e (.inr ⟨.inl i, 1⟩))
  signLine i := β (e (.inr ⟨.inr (.inl i), 0⟩))
  trivialLine i := β (e (.inr ⟨.inr (.inr i), 0⟩))
  holomorphic i := β (e (.inl i))

theorem lemma47ProductWeight_row {n : ℕ} (e : X ≃ Fin n) (β : Fin n → ℤ) (c : C) :
    (lemma47ProductWeight e β).row c = β ((lemma47ProductAxes.trans e) c) := by
  rcases c with (i | i) | ((i | i) | i) <;> rfl

end ClassicalFPP.SectionFour
