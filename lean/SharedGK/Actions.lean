import SharedGK.StandardCoordinates
import SharedGK.Basic

/-! Joint actions in a fixed coordinate presentation. -/

noncomputable section

open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g}

namespace PairCoordinates

/-- Every actual presentation forces the algebraic definition of compatibility. -/
theorem algebraic (R : P.toGKCoordinates.Presentation) :
    ∃ S : P.toGKCoordinates.Presentation, P.realization = .algebraic S := by
  cases h : P.realization with
  | algebraic S => exact ⟨S, rfl⟩
  | schematic h' => exact (h' ⟨R⟩).elim

end PairCoordinates

namespace GKModule

variable (R : P.toGKCoordinates.Presentation)

/-- A joint representation on the prescribed group. -/
abbrev joint (X : GKModule.{u} P) : JointRepresentation.{u} R.K g :=
  ⟨X.V, R.action X.coaction, X.action⟩

/-- Any ABPTV module defines a joint action on the same space. -/
def ofJoint (X : JointRepresentation.{u} R.K g)
    (h : IsGKModule R.pair X.compactAction X.lieAction) : GKModule.{u} P where
  V := X.V
  action := X.lieAction
  coaction := (R.exists_coaction h.1).choose
  compatible := by
    apply (P.compatible_iff_isGKModule _ _ R).mpr
    rw [(R.exists_coaction h.1).choose_spec]
    exact h

@[simp] theorem joint_ofJoint (X : JointRepresentation.{u} R.K g)
    (h : IsGKModule R.pair X.compactAction X.lieAction) :
    joint R (ofJoint (P := P) R X h) = X := by
  unfold joint ofJoint
  dsimp only
  rw [(R.exists_coaction h.1).choose_spec]

theorem isHC_ofJoint (X : JointRepresentation.{u} R.K g)
    (h : IsGKModule R.pair X.compactAction X.lieAction) :
    (ofJoint (P := P) R X h).IsHarishChandra ↔
      IsHarishChandraModule R.pair X.compactAction X.lieAction := by
  rw [isHC _ R]
  change IsHarishChandraModule R.pair (R.action (R.exists_coaction h.1).choose) X.lieAction ↔ _
  rw [(R.exists_coaction h.1).choose_spec]

end GKModule

end ClassicalFPP
