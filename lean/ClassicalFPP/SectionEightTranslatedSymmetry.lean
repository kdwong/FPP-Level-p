import ClassicalFPP.SectionEightTranslatedLabels
import AlgebraicFPP.RestrictDifferences
import AlgebraicFPP.UnitarySymmetricCharacter

/-! Negation symmetry at the nonzero contents determines the full labelled character of each positive component. -/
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
open SectionFive
namespace Sites
variable (ha : 0 < a) (ho : StrictAnti S.val)
variable (k : Fin n)
local notation "ε₀" => ((Sites.radius S k % 2 : ℤ) : ℝ)
open SectionFive.SiegelBlocks
local notation "ρ₀" => Sites.componentTrace S a ha
local notation "u₀" => Sites.rowTwist S a ha k
local notation "δ₀" => (ρ₀ - u₀)
local notation "b₁" => Sites.componentShift S a ha (δ₀)
local notation "c₁" => quaternionicContentCoordinates (Sites.rowTop S a) (Sites.rowBottom S a)
local notation "offset₀" => offset p₀ q₀
local notation "idx" => Sites.componentIndex S a

open SectionSix

include ha in
theorem component_symmetry (u : Fin n → ℝ) (hs : SymmetricDifferences S.content u) :
    SymmetricDifferences (S.content ∘ (idx)) (u ∘ (idx)) := by
  apply hs.restrict ⟨(idx),S.componentIndex_injective a ha⟩
  intro x i he
  change S.content i = S.content ((idx) x) at he
  have hx := (S.componentIndex_range a ha _).mp ⟨x,rfl⟩
  change i ∈ Set.range (idx)
  rwa [S.componentIndex_range a ha,S.grade_abs,he,← S.grade_abs]

include ho ha k in
theorem shifted_symmetry (u : Fin n → ℝ) (hs : SymmetricDifferences S.content u) :
    SymmetricDifferences (c₁) (u ∘ (idx)) := by
  intro F _
  have hn (i : Fin p₀ ⊕ Fin q₀) : S.content ((idx) i) ≠ 0 := by
    intro hz
    have hx := (S.componentIndex_range a ha _).mp ⟨i,rfl⟩
    rw [S.grade_abs,hz,contentChainGrading_zero] at hx
    exact ha.ne hx
  let G (x t : ℝ) := if x = 0 then 0 else F (x + (b₁) - offset₀) t
  have h := S.component_symmetry a ha u hs G (by simp [G])
  simpa only [Function.comp_apply,G,if_neg (hn _),S.translated_label a ha ho k] using h

include ho in
theorem recover_component (w : Fin n → ℝ)
    (hs : SymmetricDifferences S.content (fun i ↦ w i - S.content i)) :
    ∃ d : UnitaryBlockDatum p₀ q₀, d.IsValid ∧ d.lowestWeight = S.rowWeight a ∧
      d.LabelledCharacter (fun i ↦ w ((idx) i) + (b₁)) := by
  refine unitary_datum_of_symmetry (S.rowTop_antitone a ha ho) (S.rowBottom_antitone a ha ho)
    (fun i ↦ w ((idx) i) + (b₁)) ?_
  have he : (fun i ↦ w ((idx) i) + (b₁) - offset₀ - (c₁) i) =
      (fun i ↦ w i - S.content i) ∘ (idx) := by
    funext i
    rw [S.translated_label a ha ho k,Function.comp_apply]
    ring
  rw [he]
  exact S.shifted_symmetry a ha ho k _ hs

end Sites

end ClassicalFPP.SectionEight
