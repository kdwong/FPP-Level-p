import ClassicalFPP.SectionSevenSpinTorus
import ClassicalFPP.SectionSevenHalfRow
import ClassicalFPP.SectionSevenRowDominance
import ClassicalFPP.CompactHighestCoroot

/-! Highest weights of an occurring genuine compact type. The
dominance argument uses the compact root spaces of the original
Cartan and the normalized coroots in the bottom layer. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {I A₀ g₀ B : Type} [Fintype I] [DecidableEq I]
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {μ : CompactType A₀} {χ : Dual ℂ D.h}
  {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)
  (b : Basis I ℂ (Dual ℂ D.h))

include C in
theorem compact_row_bounds {n ε : ℕ} (r : Fin n → I) (hr : Function.Injective r)
    (hχ : D.IsHighestWeight μ χ)
    (hp : ∀ i, 0 < (b (r i) D.positiveElement).re)
    (hs : StrictAnti fun i ↦ (b (r i) D.positiveElement).re)
    (hroots : compactRowCoordinateRoots (Fin ε) (fun i ↦ b (r i)) ⊆
      Set.range (fun α : D.h.root ↦ α.1.toLinear))
    (hcor : ∀ α : D.h.root, ∃ c : ℂ, ∀ j, b j (D.coroot α) =
      c * b.repr α.1.toLinear j) :
    (∀ i j, i < j → |(b.repr χ (r j)).re| ≤ (b.repr χ (r i)).re) ∧
    (ε = 1 → ∀ i, 0 ≤ (b.repr χ (r i)).re) := by
  have dom : RowDominance b r ε D.positiveElement χ := by
    intro ψ hψ hpos
    obtain ⟨γ,rfl⟩ := hroots hψ
    refine ⟨D.coroot γ, D.coroot_normalized γ,hcor γ,?_⟩
    obtain ⟨v,hv,hh,hp⟩ := hχ
    exact C.compactHighest_coroot_nonneg (P.compactRationalAction μ.action) χ hv hh hp γ hpos
  exact RowDominance.conditions b r dom hr hp hs

variable {a d ε δ : ℕ} (e : Basis (Fin a ⊕ Fin d) ℂ (Dual ℂ D.h))

/-- The orientation conditions specify only the terminal sign of
an even-dimensional row. The highest weight itself is arbitrary. -/
def OrientedHighest (ε δ : ℕ) (μ : CompactType A₀) : Prop :=
  ∃ χ, D.IsHighestWeight μ χ ∧ Oriented ε (fun i ↦ e.repr χ (.inl i)) ∧
    Oriented δ (fun j ↦ e.repr χ (.inr j))

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem signed_rows_eq_spin {α : Weight a} {β : Weight d}
    (ha : SignedSpinRow ε (fun i ↦ e.repr χ (.inl i)) α)
    (hb : SignedSpinRow δ (fun j ↦ e.repr χ (.inr j)) β)
    (h₁ : Oriented ε (fun i ↦ e.repr χ (.inl i)))
    (h₂ : Oriented δ (fun j ↦ e.repr χ (.inr j))) :
    χ = spinRows e α β := by
  apply e.repr.injective
  ext i
  rcases i with i | j
  · rw [spinRows,shiftedRows,realCoordinateWeightMap_coefficients,ha.of_oriented h₁ i]
    simp
  rw [spinRows,shiftedRows,realCoordinateWeightMap_coefficients,hb.of_oriented h₂ j]
  simp

end ClassicalFPP.SectionSeven
