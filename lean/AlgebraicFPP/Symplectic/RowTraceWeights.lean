import AlgebraicFPP.Symplectic.RowSlots
import AlgebraicFPP.Symplectic.PositiveAxisCount

/-! The centre and compact character expressed by the two radical traces. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace ClassicalFPP.SectionFive.Contents
open SymplecticSum Rows

variable {p q : ℕ} (α : Weight p) (β : Weight q)

/-- The compact trace omits the opposite row. -/
def rowTrace (c : Fin p ⊕ Fin q → ℝ) : Fin p ⊕ Fin q → ℂ :=
  Sum.elim (traceEntry (c ∘ Sum.inl)) (traceEntry (c ∘ Sum.inr))

local notation "c" => labels α β

theorem left_labels : (c) ∘ Sum.inl = atRow α β := rfl

theorem right_labels : (c) ∘ Sum.inr = atRow β α := funext (labels_right α β)

theorem trace_count (i : Fin p ⊕ Fin q) :
    traceEntry (c) i =
      2 * ((lower (atRow α β) ((c) i) : ℂ) + lower (atRow β α) ((c) i)) +
      ((equal (atRow α β) ((c) i) : ℂ) + equal (atRow β α) ((c) i)) + 1 := by
  rw [traceEntry_count,lower_sum,equal_sum,left_labels,right_labels,Nat.cast_add,Nat.cast_add]

theorem trace_centre (i : Fin p ⊕ Fin q) :
    (traceEntry (c) i / 2).re = (c) i - centre α β ((c) i) := by
  rw [trace_count]
  have h : ((2 : ℂ) * ((lower (atRow α β) ((c) i) : ℂ) + lower (atRow β α) ((c) i)) +
      ((equal (atRow α β) ((c) i) : ℂ) + equal (atRow β α) ((c) i)) + 1) / 2 =
      (↑((c) i - centre α β ((c) i)) : ℂ) := by
    unfold centre
    push_cast
    ring
  rw [h,Complex.ofReal_re]

theorem shifted_weight (i : Fin p ⊕ Fin q) :
    Sum.elim (fun k ↦ (α k : ℂ)) (fun k ↦ (β k : ℂ)) i =
    compactWeight α β i + (traceEntry (c) i - rowTrace (c) i) := by
  rw [trace_count,rowTrace,left_labels,right_labels]
  cases i with
  | inl i =>
    simp only [compactWeight,Sum.elim_inl,traceEntry_count,labels_left,shifted]
    push_cast
    ring
  | inr i =>
    simp only [compactWeight,Sum.elim_inr,traceEntry_count,labels_right,shifted]
    push_cast
    ring

end ClassicalFPP.SectionFive.Contents
