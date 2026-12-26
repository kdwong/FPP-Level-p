import ClassicalFPP.SectionSevenRowEstimate
import ClassicalFPP.SectionSevenShiftCoordinates

/-! Dominance and the strict eigenvalue inequality for two spin rows. -/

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

theorem pair_estimate (ha : Antitone α) (hb : Antitone β)
    (hw : Neighbor ε α w) (hw' : Neighbor δ β w')
    (Y : D.h)
    (hY : RowCoroot e Sum.inl ε Y ∨ RowCoroot e Sum.inr δ Y) :
    0 ≤ (shiftedRows e w w' Y).re ∧
    ∀ i j : OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b),
      orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b) i ≠
        orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b) j →
      (signatureCartanDiagonalCoordinate (fun k ↦ e k Y) i -
        signatureCartanDiagonalCoordinate (fun k ↦ e k Y) j).re < (spinRows e α β Y).re + 2 := by
  let x := Sum.elim (originalCoordinate α) (originalCoordinate β)
  let y := Sum.elim (spinCoordinate w) (spinCoordinate w')
  rcases hY with hY | hY
  · obtain ⟨hy,B,hB,hs,h₁,h₂⟩ := row_estimate e Sum.inl Sum.inl_injective Y hY x y
      (originalCoordinate_antitone ha) (originalCoordinate_pos α)
      (hw.dominant ha).1 (hw.dominant ha).2
    refine ⟨hy,fun i j h ↦ lt_of_le_of_lt ?_ hs⟩
    have hz (k : Fin b) : |(e (.inr k) Y).re| ≤ 0 := by
      rw [h₂ (.inr k) (by simp)]
      simp
    simpa only [add_zero] using cross_block_bound (fun l ↦ e l Y) hB le_rfl
      (fun k ↦ h₁ (.inl k)) hz i j h
  obtain ⟨hy,B,hB,hs,h₁,h₂⟩ := row_estimate e Sum.inr Sum.inr_injective Y hY x y
    (originalCoordinate_antitone hb) (originalCoordinate_pos β)
    (hw'.dominant hb).1 (hw'.dominant hb).2
  refine ⟨hy,fun i j h ↦ lt_of_le_of_lt ?_ hs⟩
  have hz (k : Fin a) : |(e (.inl k) Y).re| ≤ 0 := by
    rw [h₂ (.inl k) (by simp)]
    simp
  simpa only [zero_add] using cross_block_bound (fun l ↦ e l Y) le_rfl hB
    hz (fun k ↦ h₁ (.inr k)) i j h

end ClassicalFPP.SectionSeven
