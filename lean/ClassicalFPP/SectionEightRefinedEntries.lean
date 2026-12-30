import ClassicalFPP.SectionEightRefineLevel
import ClassicalFPP.SectionEightComponentLabels
import ClassicalFPP.SectionEightUnitaryIndices

/-! The entries of the intermediate grading on the chosen levels and their complement. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionFour SectionSix CompactFactor

variable {n d : ℕ} {t : ℤ} {S : Sites (Fin n)}
namespace DiagonalChamber

theorem entry_cast (u : Fin n → ℝ) (i : Fin n ⊕ Fin n) :
    diagonalEntries (fun k ↦ (u k : ℂ)) i = (entry u i : ℂ) := by
  cases i <;> simp [entry,diagonalEntries]

theorem entry_opp (u : Fin n → ℝ) (i : Fin n ⊕ Fin n) :
    entry u (opposite i) = -entry u i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg,← entry_cast,← entry_cast,entries_opposite]

end DiagonalChamber

open DiagonalChamber
namespace Sites
variable (S : Sites (Fin n)) (a : ℝ)
local notation "J" => Fin n ⊕ Fin n
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "v" => DiagonalChamber.entry (Sites.componentGrade S a)

theorem complement_entry (i j : J) (hi : i ∉ S.componentSupport a)
    (h : diagonalEntries (z₁) i = diagonalEntries (z₁) j) : (v) i = (v) j := by
  rw [entry_cast,entry_cast] at h
  have he := Complex.ofReal_injective h
  have hn : |DiagonalChamber.entry S.unitaryGrade i| ≠ a := by
    intro hx
    apply hi
    change diagonalEntries (z₁) i = (a : ℂ) ∨ diagonalEntries (z₁) i = -(a : ℂ)
    rw [entry_cast,← hx]
    rcases le_total 0 (DiagonalChamber.entry S.unitaryGrade i) with h'|h'
    · exact Or.inl (by rw [abs_of_nonneg h'])
    exact Or.inr (by rw [abs_of_nonpos h',Complex.ofReal_neg,neg_neg])
  rw [S.component_entry,S.component_entry,refineLevel,refineLevel,
    ← S.unitary_entry,← S.unitary_entry,← he,if_neg hn,if_neg hn]

theorem axis_component_entry (ha : 0 < a) (i : Fin (p₀ + q₀)) :
    (v) (S.componentAxis a i) = S.content (S.componentIndex a (finSumFinEquiv.symm i)) := by
  have hu := (S.componentLevel a ha).eigen i
  rw [entry_cast] at hu
  have he := Complex.ofReal_injective hu
  rw [S.component_entry,refineLevel,← S.unitary_entry,he,abs_of_pos ha,if_pos rfl]
  obtain ⟨k|k,rfl⟩ := finSumFinEquiv.surjective i
  · rw [S.componentAxis_top] at he ⊢
    have h₀ := (S.grade_sign _).1.mp (ha.trans_eq he.symm)
    simp [DiagonalChamber.entry,componentIndex,signedContent,orientation,h₀.le]
  rw [S.componentAxis_bottom] at he ⊢
  change -S.unitaryGrade (contentNegativeLevelIndex S.unitaryGrade a k) = a at he
  have h₀ := (S.grade_sign _).2.mp (neg_pos.mp (ha.trans_eq he.symm))
  simp [DiagonalChamber.entry,componentIndex,signedContent,orientation,not_le.mpr h₀]

end Sites

end ClassicalFPP.SectionEight
