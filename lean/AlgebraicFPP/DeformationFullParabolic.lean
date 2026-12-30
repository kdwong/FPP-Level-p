import SharedGK.Modules.Basic
import ClassicalFPP.CompactTypeExistence
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.CompactTypeIndex

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace ClassicalFPP.SectionThree
open ABPTV

set_option autoImplicit false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
    {γ : PairConjugation P.pairCoordinates}

/-- Theorem 3.12 for the full parabolic. A negative multiplicity index
on a neighboring type gives indefiniteness on the entire first level.
No simplicity or induction theorem is required in this step. -/
theorem first_level_of_full_index
    (K : CompactRealization A₀)
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (D : CompactWeightData P) (X : HC.{0} R.pair)
    (μ τ : CompactType A₀)
    (H : (inCoordinates (P := P.pairCoordinates) R X).InvariantHermitianForm γ)
    (hl : D.IsLowest (inCoordinates R X).coaction μ)
    (hn : D.IsNeighbor μ τ)
    (hp : ∀ v ∈ μ.isotypic (inCoordinates R X).coaction,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hq : SectionNine.NegativeIndexAtLeast H.toForm X.obj.compactAction (R.action τ.action) 1) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (P := P) R D X) := by
  refine indefinite_firstLevel R X D H.toForm hl hn ?_
    ((SectionNine.compact_type_negative_index (J := X) (R := R) K hreal H τ).mp hq)
  letI := μ.isotypic_nontrivial_of_occurs (inCoordinates R X).coaction hl.1
  obtain ⟨u,hu⟩ := exists_ne (0 : μ.isotypic (inCoordinates R X).coaction)
  exact ⟨u,u.property,hp u u.property (fun h ↦ hu (Subtype.ext h))⟩

end ClassicalFPP.SectionThree
