import ClassicalFPP.SectionSevenFullRow
import ClassicalFPP.SectionSevenRowEstimate
import ClassicalFPP.SectionSevenShiftCoordinates

/-! Coroot bounds for a defining weight in either compact factor. -/

noncomputable section
open Module LieAlgebra ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
    {w : Fin a → ℤ} {w' : Fin b → ℤ}
  {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))

theorem original_chamber (ε : ℕ) (ha : Antitone α) :
    RowChamber ε (originalCoordinate α) := by
  refine ⟨fun i k hik ↦ ?_, fun _ i ↦ (originalCoordinate_pos α i).le⟩
  rw [abs_of_pos (originalCoordinate_pos α k)]
  exact originalCoordinate_antitone ha hik.le

theorem spin_row_estimate (ha : Antitone α) (hb : Antitone β)
    (hw : RowChamber ε (spinCoordinate w)) (hw' : RowChamber δ (spinCoordinate w'))
    (Y : D.h)
    (hY : RowCoroot e Sum.inl ε Y ∨ RowCoroot e Sum.inr δ Y) :
    0 ≤ (shiftedRows e w w' Y).re ∧
    ∃ B : ℝ, 0 ≤ B ∧ B < (spinRows e α β Y).re + 2 ∧
      ∀ j, |(e j Y).re| ≤ B := by
  let x := Sum.elim (originalCoordinate α) (originalCoordinate β)
  let y := Sum.elim (spinCoordinate w) (spinCoordinate w')
  rcases hY with hY | hY
  · obtain ⟨hy,B,hB,hs,h₁,_⟩ := row_estimate e Sum.inl Sum.inl_injective Y hY x y
      (originalCoordinate_antitone ha) (originalCoordinate_pos α) hw.1 hw.2
    exact ⟨hy,B,hB,hs,h₁⟩
  obtain ⟨hy,B,hB,hs,h₁,_⟩ := row_estimate e Sum.inr Sum.inr_injective Y hY x y
    (originalCoordinate_antitone hb) (originalCoordinate_pos β) hw'.1 hw'.2
  exact ⟨hy,B,hB,hs,h₁⟩

end ClassicalFPP.SectionSeven
