import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMinimumProjection

/-! The unitary comparison at zero and the Langlands image at positive parameter. -/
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

/-- At zero the comparison is an isomorphism. At positive parameter
the lowest types occur once and survive in the Langlands quotient.
The latter quotient is identified up to isomorphism with the image. -/
structure StandardComparison (t : ℝ) (S : J₀.V → Prop) : Prop where
  unitary : t = 0 → IsIso f
  quotient : 0 < t → ∃ Y : Representations.{0} A₀, Y.IsIrreducible ∧
    PlaneProjection.Retains J₀.V Y.V J₀.coaction Y.coaction S ∧
    Nonempty (Y ≅ intertwinerImage f)

variable {f} {t : ℝ} {S : J₀.V → Prop}
theorem StandardComparison.at_zero (h : StandardComparison f t S) (hz : t = 0) :
    Function.Injective (linearMap f) := by
  letI := h.unitary hz
  exact Function.LeftInverse.injective (g := linearMap (inv f)) fun v ↦
    LinearMap.congr_fun (congrArg linearMap (IsIso.hom_inv_id f)) v

theorem StandardComparison.positive (h : StandardComparison f t S) (ht : 0 < t) :
    LowestInImage f S := by
  obtain ⟨Y,_,hr,⟨e⟩⟩ := h.quotient ht
  let := J₀.coaction
  let := Y.coaction
  let := (intertwinerImage f).coaction
  intro U _ _ _ _ a ha hu
  obtain ⟨hm,i,hi⟩ := hr U ha hu
  let k := toComoduleHom (morphism_intertwines e.hom)
  have hinj : Function.Injective k := Function.LeftInverse.injective (g := linearMap e.inv)
    (fun v ↦ LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) v)
  refine ⟨hm,k.comp i,fun hz ↦ hi (TauCeti.Comodule.Hom.ext fun u ↦ hinj ?_)⟩
  exact (DFunLike.congr_fun hz u).trans (map_zero k.toLinearMap).symm

#print axioms StandardComparison.at_zero
#print axioms StandardComparison.positive
end PlaneRotation
end ClassicalFPP.SectionSeven
