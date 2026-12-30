import AlgebraicFPP.UnitaryInducedLowest
import AlgebraicFPP.Symplectic.LowestStandardSeries

/-! The occurrence of the labelled type in the induced series suffices to identify a standard realization. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations UnitarySection

/-- Neither minimality nor the infinitesimal character need be
assumed. Both follow from membership in the series and occurrence of
the specified compact type. -/
theorem standard_iff_occurrence : C.IsStandard ↔
    C.HasStandardCompactTypes ∧ C.HasStandardTangentRepresentations ∧
      ∀ (d : UnitaryBlockDatum p q) (hd : d.IsValid),
        C.InInducedSeries d (F.representation d) ∧
        (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs (F.representation d).coaction := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,fun d hd ↦ ?_⟩
    obtain ⟨_,ho,_⟩ := (h.2.2 d hd).1
    exact ⟨(h.2.2 d hd).2.2,ho⟩
  rintro ⟨hc,ht,hs⟩
  refine ⟨hc,ht,C.realizes_of_lowest_series ?_⟩
  intro d hd
  obtain ⟨hX,ho⟩ := hs d hd
  exact ⟨hX.lowest_of_occurs hc hd ho,hX⟩

theorem InInducedSeries.matrix_character
    (hd : d.IsValid) (hX : C.InInducedSeries d X) :
    ∃ Λ : Fin (p+q) → ℝ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
      C.HasMatrixInfinitesimalCharacter X Λ := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := hX
  let r := d.lowerOrder Q.order
  exact ⟨_,d.splitCoordinate_perm hd r.slot,Q.selected_character r hQ⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
