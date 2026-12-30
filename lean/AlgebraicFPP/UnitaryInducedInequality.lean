import AlgebraicFPP.UnitaryPrincipalGrading
import AlgebraicFPP.UnitaryRestrictedBound
import AlgebraicFPP.UnitaryExteriorBound
import AlgebraicFPP.UnitaryInducedRealization
import AlgebraicFPP.InductionStageGradeBound

/-! Every occurring highest weight dominates the prescribed weight on the positive block chamber. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

/-- Evaluation at an arbitrary strictly increasing system of block
heights, in the same ordering as the contents. -/
theorem principal_weight_inequality (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (ho : (F.compactType μ hμ).Occurs (Q.induceBlock Z).coaction)
    (b : Fin d.length → ℝ) (hb : StrictMono b) :
    (∑ i, d.lowestWeight.matrixEntry i * (b (d.coordinateBlock i) : ℂ)).re ≤
      (∑ i, μ.matrixEntry i * (b (d.coordinateBlock i) : ℂ)).re := by
  letI := R.pair.finite
  obtain ⟨a,ha,hs⟩ := Q.principal_grading b hb hd hZ (Q.inflateBlock_spec Z)
  have he := Q.exterior_bound b hb d.inductionDegree a.tangent ha
  have hv := Q.restricted_grade_bound b hb hc hd μ hμ a.tangent ha
  have h := a.induced_grade_bound _ _ hs d.inductionDegree (F.compactType μ hμ).action he hv ho
  rw [Complex.add_re] at h
  exact le_of_add_le_add_left h

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
