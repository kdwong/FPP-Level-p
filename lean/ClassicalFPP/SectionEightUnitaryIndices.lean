import ClassicalFPP.SectionEightUnitarySites
import ClassicalFPP.PairedLevel

/-! The positive member of the pair of opposite eigenspaces has the ordered upper and reversed lower coordinates. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace ClassicalFPP.SectionEight
open SectionFour
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "top₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "bot₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
open CompactFactor
local notation "J" => Fin n ⊕ Fin n
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "m₁" => (p₀ + q₀)

namespace Sites

def componentAxis (i : Fin m₁) : J :=
  Sum.map (top₀) (bot₀) (finSumFinEquiv.symm i)

theorem componentAxis_top (i : Fin p₀) :
    S.componentAxis a (finSumFinEquiv (.inl i)) = .inl ((top₀) i) := by
  simp [componentAxis]

theorem componentAxis_bottom (i : Fin q₀) :
    S.componentAxis a (finSumFinEquiv (.inr i)) = .inr ((bot₀) i) := by
  simp [componentAxis]

theorem componentAxis_injective : Function.Injective (S.componentAxis a) := by
  intro i j h
  apply finSumFinEquiv.symm.injective
  unfold componentAxis at h
  revert h
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = v
  have hn : Function.Injective (bot₀) := by
    intro b c he
    exact Fin.rev_injective ((contentLevelIndex S.unitaryGrade (-a)).injective he)
  have hp := (top₀).injective
  cases u <;> cases v <;> simp [hp.eq_iff,hn.eq_iff]

theorem componentAxis_range (k : J) :
    k ∈ Set.range (S.componentAxis a) ↔ diagonalEntries (z₁) k = a := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective u
    · rw [S.componentAxis_top]
      exact congrArg Complex.ofReal (contentLevelIndex_level S.unitaryGrade a i)
    rw [S.componentAxis_bottom]
    change -(S.unitaryGrade ((bot₀) j) : ℂ) = _
    rw [contentNegativeLevelIndex_level S.unitaryGrade a j,Complex.ofReal_neg,neg_neg]
  rcases k with i|i
  · intro hi
    obtain ⟨j,rfl⟩ := (S.top_level a i).mpr (Complex.ofReal_injective hi)
    exact ⟨_,S.componentAxis_top a j⟩
  intro hi
  change -(S.unitaryGrade i : ℂ) = (a : ℂ) at hi
  have he : S.unitaryGrade i = -a := Complex.ofReal_injective (by
    rw [Complex.ofReal_neg,← hi,neg_neg])
  obtain ⟨j,rfl⟩ := (S.bottom_level a i).mpr he
  exact ⟨_,S.componentAxis_bottom a j⟩

def componentSupport : Set (J) :=
  {k | diagonalEntries (z₁) k = a ∨ diagonalEntries (z₁) k = -a}

theorem componentLevel (ha : 0 < a) :
    PairedLevel opposite (S.componentSupport a) (diagonalEntries (z₁))
      (a : ℂ) (S.componentAxis a) where
  involutive := opposite_twice
  odd := entries_opposite _
  nonzero := Complex.ofReal_ne_zero.mpr ha.ne'
  injective := S.componentAxis_injective a
  image := S.componentAxis_range a
  support := fun _ ↦ Iff.rfl

end Sites

end ClassicalFPP.SectionEight
