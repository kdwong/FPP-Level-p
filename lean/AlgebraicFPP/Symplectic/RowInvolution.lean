import AlgebraicFPP.Symplectic.RowSlots
import AlgebraicFPP.Symplectic.PolarSelection

/-! The matching and scalar identity for each quaternionic content. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SectionFive
namespace Rows

variable {p q : ℕ} {α : Weight p} {β : Weight q}

open PolarRestriction

variable {J : Type*} [Fintype J] {x : ℝ} (e : J ≃ {i // labels α β i = x})

theorem choose (hα : Antitone α) (hβ : Antitone β) :
    ∃ (D : Frame (fun j ↦ side (e j).val)) (b : Bool), (b = true → ∀ i, D.mate i ≠ i) ∧
      ∀ i, compactWeight α β (e i).val +
        compactWeight α β (e (D.permutation b i)).val = 2 * (centre α β x : ℂ) := by
  apply Frame.choose_frame _ (fun i ↦ compactWeight α β (e i).val)
  · intro i j h
    have he := weight_opposite hα hβ ((e i).property.trans (e j).property.symm) h
    rw [(e i).property] at he
    exact he
  · intro h i
    rw [left_card e,right_card e] at h
    rw [weight_centre hα hβ (e i).val (by rw [(e i).property];exact h),(e i).property]

end Rows
end ClassicalFPP.SectionFive
