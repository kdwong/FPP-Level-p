import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalTailInclusion
import ClassicalFPP.SectionSixCompactDiagonals

/-! The zero eigenspace in ordered paired coordinates. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option quotPrecheck false
namespace ClassicalFPP.SectionSeven

variable {a b r t ε δ : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht

private theorem left_range {I K L M : Type} {f : I → L} {g : K → M} (i : L) :
    Sum.inl i ∈ Set.range (Sum.map f g) ↔ i ∈ Set.range f := by
  constructor
  · rintro ⟨x|x,h⟩
    · exact ⟨x,Sum.inl.inj h⟩
    cases h
  rintro ⟨x,rfl⟩
  exact ⟨.inl x,rfl⟩

private theorem right_range {I K L M : Type} {f : I → L} {g : K → M} (i : M) :
    Sum.inr i ∈ Set.range (Sum.map f g) ↔ i ∈ Set.range g := by
  constructor
  · rintro ⟨x|x,h⟩
    · cases h
    exact ⟨x,Sum.inr.inj h⟩
  rintro ⟨x,rfl⟩
  exact ⟨.inr x,rfl⟩

theorem tailAxis_zero {x : Fin a → ℂ} (h : ∀ i, x i = 0 ↔ a - r ≤ i.val)
    (u : CompactRowIndex (Fin ε) (Fin a)) :
    compactRowCartanWeight x u = 0 ↔ u ∈ Set.range (tailAxis hr) := by
  rcases u with u|i|i
  · exact iff_of_true rfl ⟨.inl u,rfl⟩
  · simp only [tailAxis,right_range,left_range,compactRowCartanWeight,Sum.elim_inl,Sum.elim_inr,h,tailIndex_range]
  simp only [tailAxis,right_range,compactRowCartanWeight,Sum.elim_inl,Sum.elim_inr,neg_eq_zero,h,tailIndex_range]

theorem tailAxes_zero {x : Fin a ⊕ Fin b → ℂ}
    (hx : ∀ i, x (.inl i) = 0 ↔ a - r ≤ i.val)
    (hy : ∀ i, x (.inr i) = 0 ↔ b - t ≤ i.val)
    (u : J) :
    signatureCartanDiagonalCoordinate x u = 0 ↔ u ∈ Set.range (j₀) := by
  cases u with
  | inl u =>
    rw [tailAxes,left_range]
    exact tailAxis_zero hr (x := fun i ↦ x (.inl i)) hx u
  | inr u =>
    rw [tailAxes,right_range]
    exact tailAxis_zero ht (x := fun i ↦ x (.inr i)) hy u

end ClassicalFPP.SectionSeven
