import ClassicalFPP.SectionSixVectorWeights
import ClassicalFPP.SectionSixIntegralRowTest

/-! The possible defining weights in the two integral rows. -/
noncomputable section
open Module LieAlgebra ClassicalFPP.SectionSeven Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {w : Fin a → ℤ} {w' : Fin b → ℤ}

def naturalRow (α : Weight a) (i : Fin a) : ℝ := ((α i : ℤ) : ℝ)
def signedRow (w : Fin a → ℤ) (i : Fin a) : ℝ := (w i : ℝ)

theorem naturalRow_antitone (h : Antitone α) : Antitone (naturalRow α) := by
  intro i j hij
  simp only [naturalRow,Int.cast_natCast]
  exact Nat.cast_le.mpr (h hij)

theorem naturalRow_nonneg (α : Weight a) (i : Fin a) : 0 ≤ naturalRow α i := by
  simp [naturalRow]

theorem VectorNeighbor.row (hw : VectorNeighbor ε α w) (ha : Antitone α) :
    (∀ i j, i < j → |signedRow w j| ≤ signedRow w i) ∧
    (ε = 1 → ∀ i, 0 ≤ signedRow w i) := by
  have hd : DominantRow ε w := by
    rcases hw with ⟨_,h⟩ | ⟨_,_,rfl⟩
    · exact h
    apply dominantRow_of_nonneg
    · exact fun _ _ h ↦ Int.ofNat_le.mpr (ha h)
    exact fun _ ↦ Int.natCast_nonneg _
  constructor
  · intro i j hij
    unfold signedRow
    exact_mod_cast hd.1 i j hij
  intro h i
  unfold signedRow
  exact_mod_cast hd.2 h i

theorem VectorNeighbor.off_wall (hw : VectorNeighbor ε α w) (_ : ε = 1)
    (i : Fin a) (hi : naturalRow α i = 0) : ∃ k, signedRow w k ≠ naturalRow α k := by
  rcases hw with ⟨⟨k | k,rfl⟩,_⟩ | ⟨_,h,_⟩
  · exact ⟨k,by simp [signedRow,naturalRow,minusculeShift]⟩
  · exact ⟨k,by simp [signedRow,naturalRow,minusculeShift]⟩
  have : α i = 0 := by simpa [naturalRow] using hi
  exact ((h i).ne' this).elim

theorem VectorNeighbor.weight (hw : VectorNeighbor ε α w) :
    ∃ i : CompactRowIndex (Fin ε) (Fin a), ∀ x : Fin a → ℂ,
      (∑ j, (signedRow w j - naturalRow α j) • x j) = compactRowCartanWeight x i := by
  rcases hw with ⟨⟨i | i,rfl⟩,_⟩ | ⟨rfl,_,rfl⟩
  · refine ⟨.inr (.inl i),fun x ↦ ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [signedRow,naturalRow,minusculeShift,compactRowCartanWeight]
    · intro j _ h
      simp [signedRow,naturalRow,minusculeShift,h]
    simp
  · refine ⟨.inr (.inr i),fun x ↦ ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [signedRow,naturalRow,minusculeShift,compactRowCartanWeight]
    · intro j _ h
      simp [signedRow,naturalRow,minusculeShift,h]
    simp
  exact ⟨.inl 0,fun x ↦ by simp [signedRow,naturalRow,compactRowCartanWeight]⟩

end ClassicalFPP.SectionSix
