import AlgebraicFPP.OrthogonalTailInclusion
import ClassicalFPP.SectionEightExtendsBlock
import ClassicalFPP.SectionSixCompactDiagonals

/-! The individual compact coordinate directions extend by zero on the complementary block. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix ClassicalFPP.SectionEight Matrix
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option quotPrecheck false
namespace ClassicalFPP.SectionSeven

variable {a b r t ε δ : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J₁" => OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "dc₀" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "dc₁" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin r) (Fin δ) (Fin t)

def tailSlots : Fin r ⊕ Fin t ↪ Fin a ⊕ Fin b where
  toFun := Sum.map (tailIndex hr) (tailIndex ht)
  inj' := by
    rintro (i|i) (k|k) h
    · exact congrArg Sum.inl (tailIndex_inj hr (Sum.inl.inj h))
    · cases h
    · cases h
    exact congrArg Sum.inr (tailIndex_inj ht (Sum.inr.inj h))

theorem tailSlots_diagonal (x : Fin a ⊕ Fin b → ℂ) (u : J₁) :
    (dc₀) x ((j₀) u) = (dc₁) (x ∘ tailSlots hr ht) u := by
  rcases u with (i|i|i)|(i|i|i) <;> rfl

private theorem supported_slot {k i : Fin a ⊕ Fin b}
    (h : (Pi.single k (1 : ℂ) : Fin a ⊕ Fin b → ℂ) i ≠ 0) : k = i := by
  by_contra he
  exact h (by simp [Pi.single_apply,he,Ne.symm he])

theorem tailSlots_support (k : Fin r ⊕ Fin t) (i : J)
    (h : (dc₀) (Pi.single (tailSlots hr ht k) 1) i ≠ 0) : i ∈ Set.range (j₀) := by
  have left (u : Fin a) (hu : tailSlots hr ht k = .inl u) : u ∈ Set.range (tailIndex hr) := by
    cases k with
    | inl l => exact ⟨l,Sum.inl.inj hu⟩
    | inr l => cases hu
  have right (u : Fin b) (hu : tailSlots hr ht k = .inr u) : u ∈ Set.range (tailIndex ht) := by
    cases k with
    | inl l => cases hu
    | inr l => exact ⟨l,Sum.inr.inj hu⟩
  rcases i with (i|i|i)|(i|i|i)
  · exact ⟨.inl (.inl i),rfl⟩
  · obtain ⟨l,rfl⟩ := left i (supported_slot h)
    exact ⟨.inl (.inr (.inl l)),rfl⟩
  · obtain ⟨l,rfl⟩ := left i (supported_slot (fun hx ↦ h ((congrArg Neg.neg hx).trans neg_zero)))
    exact ⟨.inl (.inr (.inr l)),rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  · obtain ⟨l,rfl⟩ := right i (supported_slot h)
    exact ⟨.inr (.inr (.inl l)),rfl⟩
  obtain ⟨l,rfl⟩ := right i (supported_slot (fun hx ↦ h ((congrArg Neg.neg hx).trans neg_zero)))
  exact ⟨.inr (.inr (.inr l)),rfl⟩

theorem tailSlots_extends (k : Fin r ⊕ Fin t) :
    ExtendsBlock (j₀) (diagonal ((dc₁) (Pi.single k 1)))
      (diagonal ((dc₀) (Pi.single (tailSlots hr ht k) 1))) := by
  refine ExtendsBlock.diagonal_of_support (tailAxes_inj hr ht) ?_ (tailSlots_support hr ht k)
  intro i
  rw [tailSlots_diagonal]
  have he : (Pi.single (tailSlots hr ht k) (1 : ℂ) : Fin a ⊕ Fin b → ℂ) ∘ tailSlots hr ht =
      Pi.single k 1 := by
    funext u
    simp only [Function.comp_apply,Pi.single_apply,(tailSlots hr ht).injective.eq_iff]
  rw [he]

end ClassicalFPP.SectionSeven
