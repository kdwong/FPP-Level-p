import AlgebraicFPP.TwoTypesCharacter

/-! Preservation of evaluation on a second compact multiplicity space after passage to the generated module. -/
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
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (d : TauCeti.Comodule ℂ A W)
variable [Module.Finite ℂ V] [Module.Finite ℂ W] (ha : FiniteTypeMultiplicities X.coaction)
local notation "i₀" => GK.linear (twoTypesInclusion X c d ha)

theorem twoTypes_evaluation {E : Type*} [AddCommGroup E] [Module ℂ E]
    (b : Module.Dual ℂ X.V) (F : CharacterCoefficient R (twoTypesHC X c d ha))
    (hf : ∀ v, F.value v = b ((i₀) v)) (β : E → W → ℂ)
    (he : letI := d
          letI := X.coaction
          ∃ f : E ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ A W X.V, ∀ u w, b (f u w) = β u w) :
    ∃ U : E ≃ₗ[ℂ] (R.action d).IntertwiningMap (twoTypesHC X c d ha).obj.compactAction,
      ∀ u w, F.value (U u w) = β u w := by
  letI := d
  letI := X.coaction
  obtain ⟨e,he'⟩ := second_type_in_coordinates X c d ha
  obtain ⟨f,hf'⟩ := he
  refine ⟨f.trans e,?_⟩
  intro u w
  rw [hf,LinearEquiv.trans_apply,he',hf']

end ClassicalFPP.ABPTV
