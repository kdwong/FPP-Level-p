import ClassicalFPP.SectionEightUnitaryCentres
import AlgebraicFPP.UnitaryLabelledCharacter
import AlgebraicFPP.UnitarySlotSpectrum

/-! Joint character multiplicities on a positive component. -/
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
namespace Sites
open SectionSix
variable (ha : 0 < a) (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card) (δ : ℝ) (hB : B.IsValid)
  (ht : ∀ i, (S.radius (contentLevelIndex S.unitaryGrade a i) : ℝ) / 2 =
    unitaryTopSite B.lowestWeight i + δ)
  (hb : ∀ j, (S.radius (contentNegativeLevelIndex S.unitaryGrade a j) : ℝ) / 2 =
    unitaryBottomSite B.lowestWeight j + δ)


/-- Projection from the two rows of the component to the original axes. -/
def componentIndex : Fin p₀ ⊕ Fin q₀ → Fin n := Sum.elim (top₀) (bot₀)

include ha in
theorem componentIndex_injective : Function.Injective (S.componentIndex a) := by
  have hn : Function.Injective (bot₀) := by
    intro b c he
    exact Fin.rev_injective ((contentLevelIndex S.unitaryGrade (-a)).injective he)
  have h (i : Fin p₀) (j : Fin q₀) : (top₀) i ≠ (bot₀) j := by
    intro he
    have h₁ := S.top_positive a ha i
    rw [he] at h₁
    exact (S.bottom_negative a ha j).not_gt h₁
  rintro (i|j) (v|w) he
  · exact congrArg Sum.inl ((top₀).injective he)
  · exact (h i w he).elim
  · exact (h v j he.symm).elim
  exact congrArg Sum.inr (hn he)

include ha in
theorem componentIndex_range (i : Fin n) :
    i ∈ Set.range (S.componentIndex a) ↔ |S.unitaryGrade i| = a := by
  rw [abs_eq ha.le,← S.top_level,← S.bottom_level]
  constructor
  · rintro ⟨j|j,rfl⟩
    · exact .inl ⟨j,rfl⟩
    exact .inr ⟨j,rfl⟩
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact ⟨.inl j,rfl⟩
  exact ⟨.inr j,rfl⟩

include ha hB ht hb in
theorem component_labels (w : Fin n → ℝ)
    (hu : B.LabelledCharacter (fun x ↦ w (S.componentIndex a x) + S.componentShift a ha δ)) :
    Nonempty (B.SlotLabels (S.componentShift a ha δ) S.content w) := by
  refine B.slot_labels _ _ _ hB (S.componentIndex a) (S.componentIndex_injective a ha) ?_ ?_ hu
  · intro x i he
    have hx := (S.componentIndex_range a ha _).mp ⟨x,rfl⟩
    rwa [S.componentIndex_range a ha,S.grade_abs,he,← S.grade_abs]
  obtain ⟨hu,hv⟩ := S.component_centres a ha B δ hB ht hb
  rintro (i|j)
  · exact hu i
  exact hv j

end Sites

end ClassicalFPP.SectionEight
