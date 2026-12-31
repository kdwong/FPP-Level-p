import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStandardWallImage
import AlgebraicFPP.PlaneCompactImage

/-! Lowest compact types of standard modules and their images. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneRotation

variable {J₀ J₁ : Representations.{0} A₀}
    (f : J₀ ⟶ J₁) (t : ℝ)
    (lowest : ∀ {V : Type} [AddCommGroup V] [Module ℂ V], TauCeti.Comodule ℂ A V → Prop)

structure StandardImage : Prop where
  unitary : t = 0 → IsIso f
  image : 0 < t → ∃ Y : Representations.{0} A₀, Y.IsIrreducible ∧
    PreservesTypes J₀ Y @lowest ∧ Nonempty (Y ≅ intertwinerImage f)

variable {f t lowest}
theorem StandardImage.standard (h : StandardImage f t @lowest)
    {S : J₀.V → Prop} (hs : ∀ Y : Representations.{0} A₀,
      PreservesTypes J₀ Y @lowest → PlaneProjection.Retains J₀.V Y.V J₀.coaction Y.coaction S) :
    StandardComparison f t S := by
  refine ⟨h.unitary,fun ht ↦ ?_⟩
  obtain ⟨Y,hY,hv,e⟩ := h.image ht
  exact ⟨Y,hY,hs Y hv,e⟩

#print axioms StandardImage.standard
end PlaneRotation
end ClassicalFPP.SectionSeven
