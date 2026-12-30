import ClassicalFPP.SectionFourMatrixTensorOccurrence
import ClassicalFPP.SectionFourOriginalRationalOccurrence
import ClassicalFPP.SectionFourOriginalDirectionalTransfer

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

/-- The tensor-occurrence theorem for the original rational compact
group, with no additional multiplicity or equivariance hypothesis. -/
theorem original_rational_tensor_occurrence (n : ℕ) :
    OriginalRationalTensorOccurrenceStatement n :=
  original_rational_tensor_occurrence_of_matrix n (matrix_tensor_occurrence n)

variable {n : ℕ}
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "ω" => originalNativeCompactWeight (n + 1)
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)

/-- The original raised horizontal strip occurs on the first
noncompact level, without an additional tensor-occurrence input. -/
theorem original_raisedPair_neighbor_unconditional
    (δ η : CompactType A₀) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (raisedPair μ i j))
    (hδ : (D).IsHighestWeight δ (ω (fun k ↦ (μ k : ℂ))))
    (hη : (D).IsHighestWeight η (ω (fun k ↦ (raisedPair μ i j k : ℂ)))) :
    (D).IsNeighbor δ η :=
  original_raisedPair_neighbor (original_rational_tensor_occurrence n)
    δ η μ hμ i j hij hstrip hdom hδ hη

/-- The original lowered horizontal strip is the contragredient
first-level occurrence, with no additional occurrence input. -/
theorem original_loweredPair_neighbor_unconditional
    (δ η : CompactType A₀) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (loweredPair μ i j))
    (hδ : (D).IsHighestWeight δ (ω (fun k ↦ (μ k : ℂ))))
    (hη : (D).IsHighestWeight η (ω (fun k ↦ (loweredPair μ i j k : ℂ)))) :
    (D).IsNeighbor δ η :=
  original_loweredPair_neighbor (original_rational_tensor_occurrence n)
    δ η μ hμ i j hij hstrip hdom hδ hη

/-- The folded outer-row inequalities give the actual original
directional neighbour. Dominance and tensor occurrence are conclusions. -/
theorem original_directional_neighbor_unconditional
    (δ η : CompactType A₀) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (ε : UnitaryDirection) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε i j))
    (hδ : (D).IsHighestWeight δ (ω (fun k ↦ (μ k : ℂ))))
    (hη : (D).IsHighestWeight η (ω (fun k ↦ (unfoldedDirectionalWeight μ ε i j k : ℂ)))) :
    (D).IsNeighbor δ η :=
  original_directional_neighbor (original_rational_tensor_occurrence n)
    δ η μ hμ ε i j hij hp hn hrows hδ hη

end ClassicalFPP.SectionFour
