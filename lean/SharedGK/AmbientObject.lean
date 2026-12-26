import SharedGK.HCTheorem

/-! Evaluation of an object of the Harish-Chandra category on its original space. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive

set_option autoImplicit false

abbrev ambientJoint (Y : HC.{0} H) : JointRepresentation.{0} (R).K (ℂ ⊗[ℝ] g₀) :=
  Y.obj.toJointRepresentation

theorem ambientJoint_hc (Y : HC.{0} H) : IsHarishChandraModule (R).pair
    (ambientJoint C Y).compactAction (ambientJoint C Y).lieAction :=
  Y.obj.isHC_iff.mp Y.property

/-- The rational coaction of the given object on the original module. -/
abbrev ambientAction (Y : HC.{0} H) : HarishChandraAction P Y.obj.V :=
  HarishChandraAction.fromJoint (P := P) R (ambientJoint C Y) (ambientJoint_hc C Y)

abbrev PresentationDatum (Y : HC.{0} H) (μ a : C.Weight) :=
  CorrespondingLeviDatum C (ambientAction C Y) μ a

end ClassicalFPP.ABPTV
