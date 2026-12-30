import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.ProductRationalFirstLevel

/-! Definition 2.1 expressed by means of the coaction on the given object. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
  (D : CompactWeightData P) (X : HC.{u} R.pair)

/-- All lowest types and all their neighbors are included, with full multiplicity. -/
theorem firstLevel_coaction :
    firstLevel R D X = rationalFirstNoncompactLevel D
      (inCoordinates (P := P.pairCoordinates) R X).coaction := by
  have hτ (τ : CompactType A₀) : D.IsLowestJoint R X.obj.toJointRepresentation τ ↔
      D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction τ :=
    D.lowest_joint_iff (R := R) (inCoordinates (P := P.pairCoordinates) R X) τ
  simp only [firstLevel, rationalFirstNoncompactLevel,
    inCoordinates_isotypic (S := P.pairCoordinates) R X, hτ, neighbor_iff]

end ClassicalFPP.ABPTV
