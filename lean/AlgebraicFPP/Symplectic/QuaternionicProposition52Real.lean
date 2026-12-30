import AlgebraicFPP.Symplectic.QuaternionicProposition52Member
import ClassicalFPP.SectionFiveParameterStages
import ClassicalFPP.SectionFiveQuaternionicFullRootCoordinates
import ClassicalFPP.SectionFiveQuaternionicAbsoluteGap

/-! Proposition 5.2 for the real infinitesimal character of the given module. -/
noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  {u w : ℕ} {γ : Weight u} {η : Weight w} (o : TailOrder α β γ η)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "C" => quaternionicContentCompatiblePositiveCartan α β hα hβ

include hX hlow hμ in
/-- The prescribed constituent of the normalized ordinary induction
exists for every real infinitesimal character, including singular
parameters and parameters inside the fundamental parallelepiped. -/
theorem proposition52_real_parameter
    (hord : OrdinaryCorrespondenceStatement)
    (hKS : QuaternionicStandardIntertwinersStatement.{0})
    (hn : 0 < p + q)
    (Λ : (C).DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    ∃ f : CartanData, HasFineRows α β hα hβ X f ∧ RetainedConstituent α β hα hβ X μ o f := by
  obtain ⟨i⟩ : Nonempty (Fin p ⊕ Fin q) := by
    by_cases h : 0 < p
    · exact ⟨.inl ⟨0,h⟩⟩
    exact ⟨.inr ⟨0,by omega⟩⟩
  let I := quaternionicContentBottomLayerInput α β hα hβ i X μ hX hlow hμ
  have h23 := ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair p q)
  have hr := (selected_absolute_character I h23 (originalQuaternionicFullWeightBasis p q)
    (originalQuaternionicFull_rootSystem_range p q) Λ hχ).1
  obtain ⟨f,⟨hf,_,_⟩,_⟩ := fine_coordinates α β hα hβ X μ hX hlow hμ h23 i hr
  exact ⟨f,hf,proposition52_retained_constituent α β hα hβ X μ hX hlow hμ o hord hKS hf⟩

end ClassicalFPP.SectionFive
