import AlgebraicFPP.CompactInCoordinates
import AlgebraicFPP.TwoTypesHC
import AlgebraicFPP.CompactTypeEquiv

/-! Evaluation-compatible identifications of the two multiplicity spaces. -/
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

theorem first_type_in_coordinates :
    letI := c
    letI := X.coaction
    ∃ E : TauCeti.Comodule.Hom ℂ A V X.V ≃ₗ[ℂ]
        (R.action c).IntertwiningMap (twoTypesHC X c d ha).obj.compactAction,
      ∀ f v, (i₀) (E f v) = f v := by
  letI := c
  letI := X.coaction
  obtain ⟨e,he⟩ := compact_in_coordinates X c
  exact ⟨e.trans (compactHomEquiv X _ _ (firstType_le X (R.action c) (R.action d))),he⟩

theorem second_type_in_coordinates :
    letI := d
    letI := X.coaction
    ∃ E : TauCeti.Comodule.Hom ℂ A W X.V ≃ₗ[ℂ]
        (R.action d).IntertwiningMap (twoTypesHC X c d ha).obj.compactAction,
      ∀ f w, (i₀) (E f w) = f w := by
  letI := d
  letI := X.coaction
  obtain ⟨e,he⟩ := compact_in_coordinates X d
  exact ⟨e.trans (compactHomEquiv X _ _ (secondType_le X (R.action c) (R.action d))),he⟩

end ClassicalFPP.ABPTV
