import SharedGK.AmbientObject

/-! Recovering inducing modules with their full compact actions. -/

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
local notation "F" => leviIdentity Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree


set_option autoImplicit false

/-- The coordinate form of a given object in the Levi category. -/
abbrev writeLevi (W : HC.{0} J) : GKModule.{0} Q.leviPair :=
  GKModule.coordinates (P := Q.leviPair) L W.obj

theorem writeLevi_compact (W : HC.{0} J) :
    (L).action (writeLevi C W).coaction = W.obj.compactAction :=
  GKModule.coordinates_action (P := Q.leviPair) L W.obj

theorem writeLevi_joint (W : HC.{0} J) :
    (writeLevi C W).joint L = W.obj.toJointRepresentation := by
  unfold GKModule.joint
  rw [writeLevi_compact]
  rfl

theorem writeLevi_hc (W : HC.{0} J) : (writeLevi C W).IsHarishChandra := by
  rw [GKModule.isHC _ L, writeLevi_compact]
  exact W.obj.isHC_iff.mp W.property

theorem writeLevi_simple (W : HC.{0} J) (hs : Simple W) : (writeLevi C W).IsIrreducible := by
  rw [GKModule.simple_iff _ L]
  change ((writeLevi C W).joint L).JointlyIrreducible
  rw [writeLevi_joint]
  exact (GK.simple_iff _).mp ((HC.simple_iff _).mp hs)

def writeLeviIso (W : HC.{0} J) : realizeLevi C (writeLevi C W) (writeLevi_hc C W) ≅ W :=
  (harishChandra J).isoMk (GKModule.fromCoordinates (P := Q.leviPair) L W.obj)

end ClassicalFPP.ABPTV
