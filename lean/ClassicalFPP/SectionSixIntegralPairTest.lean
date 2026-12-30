import ClassicalFPP.SectionSixRootGradingSign
import ClassicalFPP.SectionSixIntegralShift
import ClassicalFPP.SectionSixCompactDiagonals

/-! The two defining shifts and exclusion of the first forbidden root power. -/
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
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))

theorem integral_shift_coordinates (hw : VectorNeighbor ε α w) (hw' : VectorNeighbor δ β w') :
    ∃ (i : CompactRowIndex (Fin ε) (Fin a)) (j : CompactRowIndex (Fin δ) (Fin b)),
      ∀ T : D.h, (signedRows e w w' - integralRows e α β) T =
        compactRowCartanWeight (fun k ↦ e (.inl k) T) i -
          compactRowCartanWeight (fun k ↦ e (.inr k) T) j := by
  obtain ⟨i,hi⟩ := hw.weight
  obtain ⟨j,hj⟩ := hw'.weight
  refine ⟨i,compactRowOpposite _ _ j,fun T ↦ ?_⟩
  rw [compactRowCartanWeight_opposite,sub_neg_eq_add, ← hi, ← hj]
  unfold integralRows signedRows
  rw [← map_sub,realCoordinateWeightMap_sum,LinearMap.sum_apply,Fintype.sum_sum_type]
  simp only [LinearMap.smul_apply,Pi.sub_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem integral_pair_test (ha : Antitone α) (hb : Antitone β)
    (hw : VectorNeighbor ε α w) (hw' : VectorNeighbor δ β w')
    (Y : D.h) (γ : Dual ℂ D.h) (hγ : γ Y = 2)
    (hprop : ∃ c : ℂ, ∀ j, e j Y = c * e.repr γ j)
    (hY : RowCoroot e Sum.inl ε Y ∨ RowCoroot e Sum.inr δ Y)
    (m : ℕ) (hm : integralRows e α β Y = (m : ℂ)) :
    ∃ Z : D.h, ∀ i j : OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b),
      orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b) i ≠
        orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b) j →
      (signatureCartanDiagonalCoordinate (fun k ↦ e k Z) i -
        signatureCartanDiagonalCoordinate (fun k ↦ e k Z) j).re <
          ((signedRows e w w' - integralRows e α β) Z + ((m : ℂ)+1)*γ Z).re := by
  let x := Sum.elim (naturalRow α) (naturalRow β)
  let y := Sum.elim (signedRow w) (signedRow w')
  rcases hY with hY | hY
  · obtain ⟨Z,B,hB,hs,h₁,h₂⟩ := integral_row_test e Sum.inl Sum.inl_injective Y γ hγ hprop hY x y
      (naturalRow_antitone ha) (naturalRow_nonneg α) (hw.row ha).1 (hw.row ha).2 hw.off_wall m hm
    refine ⟨Z,fun i j h ↦ lt_of_le_of_lt ?_ hs⟩
    have hz (k : Fin b) : |(e (.inr k) Z).re| ≤ 0 := by
      rw [h₂ (.inr k) (by simp)]
      simp
    simpa only [add_zero] using cross_block_bound (fun l ↦ e l Z) hB le_rfl
      (fun k ↦ h₁ (.inl k)) hz i j h
  obtain ⟨Z,B,hB,hs,h₁,h₂⟩ := integral_row_test e Sum.inr Sum.inr_injective Y γ hγ hprop hY x y
    (naturalRow_antitone hb) (naturalRow_nonneg β) (hw'.row hb).1 (hw'.row hb).2 hw'.off_wall m hm
  refine ⟨Z,fun i j h ↦ lt_of_le_of_lt ?_ hs⟩
  have hz (k : Fin a) : |(e (.inl k) Z).re| ≤ 0 := by
    rw [h₂ (.inl k) (by simp)]
    simp
  simpa only [zero_add] using cross_block_bound (fun l ↦ e l Z) le_rfl hB
    hz (fun k ↦ h₁ (.inr k)) i j h

end ClassicalFPP.SectionSix
