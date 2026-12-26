import ClassicalFPP.SectionSevenCompactRows
import ClassicalFPP.SectionSevenFullRow

/-! Two standard rows on a compact Cartan. These conditions on
the roots are independent of the representation. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} {A₀ g B : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A₀ g} {D : CompactWeightData P}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)

/-- The two ordered orthogonal rows of roots with the coroot
directions in the dual coordinates. -/
structure OrthogonalRows (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (ε δ : ℕ) : Prop where
  first_pos : ∀ i, 0 < (e (.inl i) D.positiveElement).re
  second_pos : ∀ j, 0 < (e (.inr j) D.positiveElement).re
  first_order : StrictAnti (fun i ↦ (e (.inl i) D.positiveElement).re)
  second_order : StrictAnti (fun j ↦ (e (.inr j) D.positiveElement).re)
  roots : Set.range (fun γ : D.h.root ↦ γ.1.toLinear) =
    compactRowCoordinateRoots (Fin ε) (fun i ↦ e (.inl i)) ∪
    compactRowCoordinateRoots (Fin δ) (fun k ↦ e (.inr k))
  coroot : ∀ γ : D.h.root, ∃ c : ℂ, ∀ i, e i (D.coroot γ) = c * e.repr γ.1.toLinear i

include C in
theorem OrthogonalRows.chambers (R : OrthogonalRows e ε δ)
    (ν : CompactType A₀) (w : Fin a → ℤ) (z : Fin b → ℤ)
    (hν : D.IsHighestWeight ν (shiftedRows e w z)) :
    RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z) := by
  have ha := compact_row_bounds C e (ε := ε) Sum.inl Sum.inl_injective
    hν R.first_pos R.first_order (by rw [R.roots]; exact Set.subset_union_left) R.coroot
  have hb := compact_row_bounds C e (ε := δ) Sum.inr Sum.inr_injective
    hν R.second_pos R.second_order (by rw [R.roots]; exact Set.subset_union_right) R.coroot
  simpa only [RowChamber,spinCoordinate,shiftedRows,realCoordinateWeightMap_coefficients,
    Sum.elim_inl,Sum.elim_inr,Complex.ofReal_re] using And.intro ha hb

end ClassicalFPP.SectionSeven
