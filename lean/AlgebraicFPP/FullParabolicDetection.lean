import SharedGK.Modules.Basic
import AlgebraicFPP.DetectedTensorType
import AlgebraicFPP.DeformationFullParabolic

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


set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable (K : CompactRealization A₀) (D : CompactWeightData P)
    {E : Type} [AddCommGroup E] [Module ℂ E]

local notation "π" => (letI := P.adjoint; D.noncompact.instComodule)

/-- For the full parabolic the tensor condition in (4) follows
from (D4) with the noncompact tangent representation. -/
theorem neighbor_of_detection (μ τ : CompactType A₀)
    (φ : (D.noncompact ⊗[ℂ] (Fin μ.dim → ℂ)) →ₗ[ℂ] E)
    (h : φ.comp (projectType K τ (directionTensor (π) μ.action)) ≠ 0) :
    D.IsNeighbor μ τ :=
  occurs_of_tensor_detection K μ τ (π) φ h

/-- The full-parabolic transfer from the residual index in Theorem 3.12.
The character on the complementary factors is absent. -/
theorem first_level_of_full_detection
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (X : HC.{0} R.pair) (μ τ : CompactType A₀)
    (H : (inCoordinates (P := P.pairCoordinates) R X).InvariantHermitianForm γ)
    (hl : D.IsLowest (inCoordinates R X).coaction μ)
    (φ : (D.noncompact ⊗[ℂ] (Fin μ.dim → ℂ)) →ₗ[ℂ] E)
    (h : φ.comp (projectType K τ (directionTensor (π) μ.action)) ≠ 0)
    (hp : ∀ v ∈ μ.isotypic (inCoordinates R X).coaction,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hq : SectionNine.NegativeIndexAtLeast H.toForm X.obj.compactAction (R.action τ.action) 1) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (P := P) R D X) :=
  first_level_of_full_index K hreal D X μ τ H hl (neighbor_of_detection K D μ τ φ h) hp hq

end ClassicalFPP.SectionThree
