import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneContentCut

/-! The support of the intermediate grading consists precisely of the exterior sites. -/
noncomputable section
open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
variable {a b : ℕ} {α : Weight a} {β : Weight b}


namespace Cut

def Proper (_C : Cut α β) : Prop := rank α β < a ∨ zeroLength β < b

variable (C : Cut α β)
local notation "v" => fun i : Fin a ⊕ Fin b ↦ contents α β 0 1 (Sum.inl i)
include C

theorem collapse_left (i : Fin a) :
    collapse α β ((v) (.inl i)) = 0 ↔ a - rank α β ≤ i.val := by
  rw [C.collapse_site,← C.index_iff]
  have hi : 0 < (v) (.inl i) := C.positive i
  simp only [mixedSite,Sum.elim_inl,Nat.lt_succ_iff]
  split_ifs <;> simp_all [ne_of_gt hi]

variable (hp : ∀ i, 0 < contents α β 0 1 i)
include hp

theorem collapse_right (i : Fin b) :
    collapse α β ((v) (.inr i)) = 0 ↔ b - zeroLength β ≤ i.val := by
  have hi : 0 < (v) (.inr i) := hp (.inl (.inr i))
  rw [C.collapse_site,← C.right_iff]
  simp only [mixedSite,Sum.elim_inr]
  split_ifs <;> simp_all [ne_of_gt hi]

theorem collapse_ne (h : C.Proper) :
    ∃ i, collapse α β ((v) i) ≠ 0 := by
  rcases h with hl|hr
  · refine ⟨.inl ⟨0,by omega⟩,?_⟩
    rw [Ne,C.collapse_left]
    exact not_le.mpr (Nat.sub_pos_of_lt hl)
  refine ⟨.inr ⟨0,by omega⟩,?_⟩
  rw [Ne,C.collapse_right hp]
  exact not_le.mpr (Nat.sub_pos_of_lt hr)

#print axioms collapse_ne
end Cut
end ClassicalFPP.SectionSeven
