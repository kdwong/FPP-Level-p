import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLeadingActions
import AlgebraicFPP.PlaneRetainsTypes
import ClassicalFPP.AlgebraicKnappStein

/-! Retention in the image of a positive intertwiner and compact differentiation. -/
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


open PlaneRotation OrdinaryGrading OrdinaryGrading.PairedLines
variable {J₀ J₁ : Representations.{0} A₀}
  {r : ℕ} (T : Fin r → AlgebraicGroupLieAlgebra ℂ A)
  (f : J₀ ⟶ J₁)

local notation "T₀" => fun n ↦ A₀.inclusion (T n)
local notation "d₀" => fun n ↦ J₀.action ((T₀) n)


namespace PlaneRotation

/-- The two assertions of Proposition 6.6(2), with the Langlands
quotient realized as the image of the standard integral. -/
def LowestInImage (S : J₀.V → Prop) : Prop :=
  PlaneProjection.Retains J₀.V (intertwinerImage f).V J₀.coaction
    (intertwinerImage f).coaction S

theorem LowestInImage.injective {S : J₀.V → Prop} (h : LowestInImage f S)
    (v : J₀.V) (hv : linearMap f v = 0)
    (hs : ∀ e : Module.End ℂ J₀.V, (∀ X ∈ A₀.inclusion.range, ∀ w,
      J₀.action X (e w) = e (J₀.action X w)) → S (e v)) :
    v = 0 := by
  let := J₀.coaction
  let := (intertwinerImage f).coaction
  refine PlaneProjection.Retains.injective hP.separates hP.linearReductivity h
    (toComoduleHom (morphism_intertwines (intertwinerToImage f)))
    (intertwinerToImage_surjective f) v ?_ ?_
  · change v ∈ LinearMap.ker (linearMap (intertwinerToImage f))
    rw [ker_intertwinerToImage]
    exact hv
  intro e
  apply hs e.toLinearMap
  rintro _ ⟨D,rfl⟩ w
  change J₀.action (A₀.inclusion D) (e w) = e (J₀.action (A₀.inclusion D) w)
  rw [J₀.differential]
  exact differential_natural D e w

#print axioms LowestInImage.injective
end PlaneRotation
end ClassicalFPP.SectionSeven
