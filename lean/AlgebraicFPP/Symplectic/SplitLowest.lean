import AlgebraicFPP.CompactTorusLowest
import AlgebraicFPP.Symplectic.SplitPair
import ClassicalFPP.SectionFourLemma47DiagonalDifferential
import ClassicalFPP.SectionFourOriginalHighestDominance
import ClassicalFPP.SectionFourOriginalCompactRho

/-! The lowest compact type for the split symplectic group. -/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- The differential of the diagonal torus of the complexified maximal
compact group is the specified basis of the compact Cartan subalgebra. -/
def splitCompactTorus (n : ℕ) :
    CompactTorusMap (originalNativeCompactWeightData n) (originalNativeCompactCartanBasis n) 1 where
  restrict := lemma47NativeDiagonalCoordinate n
  tangent i := by
    rw [one_smul]
    apply (originalCompactTangentEquiv n).symm.injective
    change _ = (originalCompactTangentEquiv n).symm
      (originalCompactTangentEquiv n (originalNativeCompactCartanBasis n i).val)
    rw [LieEquiv.symm_apply_apply]
    apply (originalNativeCompactLieEquiv n).injective
    simp only [LieEquiv.coe_toLieHom]
    rw [lemma47NativeDiagonalCoordinate_tangent, originalNativeCompactCartanBasis_matrix,
      Matrix.diagonal_single]

/-- Every highest weight of a rational compact type is an integral row. -/
theorem split_highest_integral (n : ℕ) (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (ξ : Module.Dual ℂ (originalNativeCompactCartan n))
    (hξ : (originalNativeCompactWeightData n).IsHighestWeight δ ξ) :
    ∃ μ : Fin n → ℤ, ξ = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) := by
  obtain ⟨μ,hμ⟩ := (splitCompactTorus n).integral hξ
  refine ⟨μ,originalNativeCompactWeightCoordinates_injective n ?_⟩
  rw [originalNativeCompactWeight_coordinates]
  funext i
  exact (one_mul _).symm.trans (hμ i)

/-- Every simple Harish–Chandra module for the split symplectic pair
has a lowest compact type with dominant integral highest weight. -/
theorem split_exists_lowest_row {m : ℕ}
    (X : HC.{0} (splitSymplecticPresentation (m + 1)).pair)
    (hi : (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).IsIrreducible) :
    ∃ (μ : Fin (m + 1) → ℤ) (δ : CompactType (compactSymplecticCoordinateAlgebra (m + 1))),
      Antitone μ ∧
      (originalNativeCompactWeightData (m + 1)).IsLowest
        (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).coaction δ ∧
      (originalNativeCompactWeightData (m + 1)).IsHighestWeight δ
        (originalNativeCompactWeight (m + 1) (fun i ↦ (μ i : ℂ))) := by
  letI : Nontrivial X.obj.V := hi.1
  obtain ⟨δ,hδ⟩ := (splitCompactTorus (m + 1)).exists_lowest one_ne_zero
    (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).coaction
  obtain ⟨ξ,hξ⟩ := (originalNativeCompactWeightData (m + 1)).exists_highestWeight δ
  obtain ⟨μ,rfl⟩ := split_highest_integral (m + 1) δ ξ hξ
  exact ⟨μ,δ,originalCompactType_highestWeight_antitone δ μ hξ,hδ,hξ⟩

end ClassicalFPP.SectionFour
