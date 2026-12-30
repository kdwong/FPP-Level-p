import SharedGK.Modules.Basic

/-! Identification of the rational multiplicity space with compact intertwiners, preserving values. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] (X : Representations.{0} P)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V)

theorem compact_in_coordinates :
    letI := c
    letI := X.coaction
    ∃ E : TauCeti.Comodule.Hom ℂ A V X.V ≃ₗ[ℂ]
        (R.action c).IntertwiningMap X.compactAction,
      ∀ f v, E f v = f v := by
  letI := c
  letI := X.coaction
  rw [← X.action_coaction]
  exact ⟨R.homEquiv c X.coaction,fun _ _ ↦ rfl⟩

end ClassicalFPP.ABPTV
