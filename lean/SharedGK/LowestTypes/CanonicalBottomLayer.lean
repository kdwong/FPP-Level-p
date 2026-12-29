import SharedGK.Modules.Basic
import SharedGK.LowestTypes.BottomLayer
import SharedGK.Normalization.RadicalDeterminant
import SharedGK.Comparison.CanonicalRight
import ClassicalFPP.RationalCompactCompleteReducibility

/-! The canonical presentations on all complex points. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

local notation "𝒜" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The representations in the proper-parabolic conclusion are joint
representations of the specified groups of complex points. Complete
reducibility of both compact groups follows from the Cartan data. -/
theorem selected_on_points (h23 : ∀ [R : P.pairCoordinates.Presentation], Theorem23Statement P) (C : BottomLayerCartan D Q)
    (Y : HC.{0} (ambient P C.ambient_isLinearlyReductive)) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Y.obj.toJointRepresentation.JointlyIrreducible)
    (hl : D.IsLowestJoint (ambientPresentation P C.ambient_isLinearlyReductive) Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    SelectedConstituent C Y δ μ a
      (fun Z ↦ (induced Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
        Q.degree Z).toJointRepresentation) :=
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  (selected_of_statement h23 C Y δ μ a hs hl hw ha hq).of_same_subquotients
      (induced_joint_subquotient_iff Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
        Q.degree)

/-- For the full parabolic the identification is the identity on the given
joint representation. -/
theorem full_on_points (h23 : ∀ [R : P.pairCoordinates.Presentation], Theorem23Statement P) (D : CompactWeightData P)
    (hr : RationalComodule.IsLinearlyReductive.{0} 𝒜)
    (Y : HC.{0} (ambient P hr))
    (δ : CompactType A₀) (hl : D.IsLowestJoint (ambientPresentation P hr) Y.obj.toJointRepresentation δ) :
    letI := ambientPresentation P hr
    FullConstituent D Y δ :=
  letI := ambientPresentation P hr
  full_of_statement h23 D Y δ hl

end ClassicalFPP.ABPTV
