import AlgebraicFPP.Symplectic.RowDeviation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Complex.Basic

/-! The compact weights and the two rows on an arbitrary content fibre. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SectionFive
namespace Rows

variable {p q : ℕ} {α : Weight p} {β : Weight q}

open SymplecticSum

def labels (α : Weight p) (β : Weight q) (i : Fin p ⊕ Fin q) :=
  content (sites α β) (Sum.elim (site α) (site β) i)

def side : Fin p ⊕ Fin q → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)

def compactWeight (α : Weight p) (β : Weight q) (i : Fin p ⊕ Fin q) : ℂ :=
  (Sum.elim (shifted α β) (shifted β α) i : ℝ)

theorem labels_left (α : Weight p) (β : Weight q) (i : Fin p) :
    labels α β (.inl i) = atRow α β i := rfl

theorem labels_right (α : Weight p) (β : Weight q) (i : Fin q) :
    labels α β (.inr i) = atRow β α i := by simp [atRow,labels,swap α β]

theorem weight_same (hα : Antitone α) (hβ : Antitone β) {i j : Fin p ⊕ Fin q}
    (h : labels α β i = labels α β j) (he : side i = side j) :
    compactWeight α β i = compactWeight α β j := by
  cases i <;> cases j <;> simp only [side,Sum.elim_inl,Sum.elim_inr] at he
  · exact congrArg Complex.ofReal (shifted_same hα hβ h)
  · cases he
  · cases he
  · rw [labels_right,labels_right] at h
    exact congrArg Complex.ofReal (shifted_same hβ hα h)

theorem weight_opposite (hα : Antitone α) (hβ : Antitone β) {i j : Fin p ⊕ Fin q}
    (h : labels α β i = labels α β j) (he : side i ≠ side j) :
    compactWeight α β i + compactWeight α β j =
    2 * (centre α β (labels α β i) : ℂ) := by
  cases i <;> cases j
  · exact (he rfl).elim
  · rw [labels_left,labels_right] at h
    rw [labels_left]
    simpa [compactWeight] using congrArg Complex.ofReal
        (shifted_opposite hα hβ h)
  · rw [labels_right,labels_left] at h
    rw [labels_right,← centre_swap α β]
    simpa [compactWeight] using congrArg Complex.ofReal
        (shifted_opposite hβ hα h)
  · exact (he rfl).elim

theorem weight_centre (hα : Antitone α) (hβ : Antitone β) (i : Fin p ⊕ Fin q)
    (hne : equal (atRow α β) (labels α β i) ≠ equal (atRow β α) (labels α β i)) :
    compactWeight α β i = (centre α β (labels α β i) : ℂ) := by
  cases i with
  | inl i => exact congrArg Complex.ofReal (shifted_central hα hβ i hne)
  | inr i =>
    rw [labels_right] at hne ⊢
    rw [← centre_swap α β]
    exact congrArg Complex.ofReal (shifted_central hβ hα i hne.symm)

variable {J : Type*} [Fintype J] {x : ℝ} (e : J ≃ {i // labels α β i = x})

theorem left_card :
    Fintype.card {j // side (e j).val = true} = equal (atRow α β) x := by
  let E : {i // atRow α β i = x} → {j // side (e j).val = true} := fun i ↦
    ⟨e.symm ⟨.inl i.val,i.property⟩,by rw [Equiv.apply_symm_apply]; rfl⟩
  have he (i : {i // atRow α β i = x}) : (e (E i).val).val = Sum.inl i.val := by simp [E]
  have hE : Function.Bijective E := by
    constructor
    · intro i k h
      exact Subtype.ext (Sum.inl.inj ((he i).symm.trans ((congrArg
        (fun a ↦ (e a.val).val) h).trans (he k))))
    · intro j
      have hj := j.property
      have hv := (e j.val).property
      cases ht : (e j.val).val with
      | inl i =>
        rw [ht] at hv
        exact ⟨⟨i,hv⟩,Subtype.ext (e.injective (Subtype.ext ((he _).trans ht.symm)))⟩
      | inr i => rw [ht] at hj; cases hj
  rw [← Fintype.card_congr (Equiv.ofBijective E hE),Fintype.card_subtype]
  rfl

theorem right_card :
    Fintype.card {j // side (e j).val = false} = equal (atRow β α) x := by
  let E : {i // atRow β α i = x} → {j // side (e j).val = false} := fun i ↦
    ⟨e.symm ⟨.inr i.val,(labels_right α β i.val).trans i.property⟩,
      by rw [Equiv.apply_symm_apply]; rfl⟩
  have he (i : {i // atRow β α i = x}) : (e (E i).val).val = Sum.inr i.val := by simp [E]
  have hE : Function.Bijective E := by
    constructor
    · intro i k h
      exact Subtype.ext (Sum.inr.inj ((he i).symm.trans ((congrArg
        (fun a ↦ (e a.val).val) h).trans (he k))))
    · intro j
      have hj := j.property
      have hv := (e j.val).property
      cases ht : (e j.val).val with
      | inr i =>
        rw [ht,labels_right] at hv
        exact ⟨⟨i,hv⟩,Subtype.ext (e.injective (Subtype.ext ((he _).trans ht.symm)))⟩
      | inl i => rw [ht] at hj; cases hj
  rw [← Fintype.card_congr (Equiv.ofBijective E hE),Fintype.card_subtype]
  rfl

end Rows
end ClassicalFPP.SectionFive
