import ClassicalFPP.PairedRowCoordinates
import ClassicalFPP.SectionSixOriginalRootRestriction
import ClassicalFPP.SectionSixSignatureLevels

/-! Full Cartan roots as paired coordinate differences. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

theorem signaturePlaneReorder_opposite (i : (E ⊕ F) ⊕ ((I ⊕ K) ⊕ (I ⊕ K))) :
    signaturePlaneReorder E I F K (compactRowOpposite (E ⊕ F) (I ⊕ K) i) =
      orthogonalCompactOpposite E I F K (signaturePlaneReorder E I F K i) := by
  rcases i with (e | f) | (i | k) | (i | k) <;> rfl

theorem signature_all_row_root_differences {V : Type*} [AddCommGroup V] (e : I ⊕ K → V) :
    pairedWeightDifferences (orthogonalCompactOpposite E I F K)
      (signatureCartanWeight (fun i ↦ e (.inl i)) (fun k ↦ e (.inr k))) =
        compactRowCoordinateRoots (E ⊕ F) e := by
  have he := pairedWeightDifferences_reindex (compactRowOpposite (E ⊕ F) (I ⊕ K))
    (orthogonalCompactOpposite E I F K) (signaturePlaneReorder E I F K)
    (signaturePlaneReorder_opposite E I F K) (compactRowCartanWeight e)
    (signatureCartanWeight (fun i ↦ e (.inl i)) (fun k ↦ e (.inr k)))
    (by rintro ((e | f) | ((i | k) | (i | k))) <;> rfl)
  rw [← he]
  exact compactRow_matrix_root_differences e

end ClassicalFPP.SectionSix
