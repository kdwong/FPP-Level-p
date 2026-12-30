import AlgebraicFPP.UnitaryInductionArbitrary
import AlgebraicFPP.UnitaryStandardCriterion
import AlgebraicFPP.UnitaryHighestOccurrence

/-! The canonical constituent in prescribed matrix coordinates, independently of the chosen compact labels. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1390000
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

open Langlands.HarishChandra

/-- In a given matrix realization, any representative of the
prescribed compact highest weight selects exactly one simple
Harish–Chandra module up to isomorphism. Its multiplicity is one,
its compact norm is minimal, and its infinitesimal character is the
prescribed signed list. -/
theorem canonical_selection (hn : 0 < p + q) (hd : d.IsValid)
    (τ : CompactType A) (hτ : C.compact.HasHighestWeight τ d.lowestWeight) :
    ∃ X : HC.{0} R.pair, Simple X ∧
      C.InInducedSeries d (ABPTV.inCoordinates R X) ∧
      τ.OccursOnce (ABPTV.inCoordinates R X).coaction ∧
      (∀ (μ : UnitaryWeight p q), μ.IsDominantIntegral → ∀ σ : CompactType A,
        C.compact.HasHighestWeight σ μ → σ.Occurs (ABPTV.inCoordinates R X).coaction →
          d.lowestWeight.cost ≤ μ.cost) ∧
      (∃ Λ : Fin (p+q) → ℝ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
        C.HasMatrixInfinitesimalCharacter (ABPTV.inCoordinates R X) Λ) ∧
      ∀ Y : Representations.{0} P, Y.IsIrreducible → C.InInducedSeries d Y →
        τ.Occurs Y.coaction → Nonempty (ABPTV.inCoordinates R X ≅ Y) := by
  let G := UnitarySignatureContext.reference C.compact F.conjugation
  let D := C.onContext G rfl
  have hc : D.HasStandardCompactTypes :=
    D.hasCompactTypes_of_rows (fun μ hμ ↦ C.compact.ofHighestWeight_spec μ hμ)
  obtain ⟨B,E,hB,hE,hBH,hEH,⟨Q⟩⟩ := D.induction_coordinates hn hd
  letI := hB
  letI := hE
  letI := hBH
  letI := hEH
  obtain ⟨X,hx,hX,ho,hu⟩ := Q.exists_selected_once hc hd
  have hs₀ := hX.onContext (C := D) F rfl
  have hs : C.InInducedSeries d (ABPTV.inCoordinates R X) := hs₀
  have he := C.compact.highest_unique _ _ _ hτ (hc.1 _ hd.2.2.2.2.2.2)
  refine ⟨X,hx,hs,he.once ho,?_,hs.matrix_character hd,?_⟩
  · intro μ hμ σ hσ h
    exact hX.cost_le hc hd μ hμ
      ((C.compact.highest_unique _ _ μ (hc.1 _ hμ) hσ).occurs h)
  intro Y hy hY h
  exact hu Y hy (hY.onContext (C := C) G rfl)
    ((C.compact.highest_unique _ _ _ (hc.1 _ hd.2.2.2.2.2.2) hτ).occurs h)

end UnitaryMatrixCoordinates

end ClassicalFPP
