import AlgebraicFPP.Symplectic.QuaternionicProposition52Member
import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SelectedRelativeIrreducible
import ClassicalFPP.SectionFiveQuaternionicProposition53Transfer
import ClassicalFPP.SectionFiveSiegelParameters
import ClassicalFPP.SectionFiveRetainedParameters
import ClassicalFPP.SectionFiveParameterStages

/-! The quaternionic symplectic case of Theorem 1.1. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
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

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))

local notation "C" => quaternionicContentCompatiblePositiveCartan α β hα hβ

include hX hlow hμ in
/-- The conclusion of Section 5 for either ordering of the compact rows.
The hypotheses on the correspondence and on unitary groups are uniform
in the lowest type, the infinitesimal character and the parabolic. -/
theorem original_sectionFiveConclusion
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    (hunit : SiegelStandard p q)
    (hord : OrdinaryCorrespondenceStatement)
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate)
    (Λ : (C).DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ ABPTV.HasProperWeaklyGood (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q) X) (hout : Λ.OutsideFPP)
    (hgood : ABPTV.GoodRangeSimple (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q)) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) (D[p,q]) X) := by
  have h23 := ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair p q)
  obtain ⟨i₀⟩ : Nonempty (Fin p ⊕ Fin q) := by
    obtain ⟨a, _, _⟩ := hout
    have ha : (C).rootSystem.root a ∈ symplecticCoordinateRoots
        (originalQuaternionicFullWeightBasis p q) := by
      rw [← originalQuaternionicFull_rootSystem_range]
      exact ⟨a, rfl⟩
    obtain ⟨i, _, _, _⟩ := ha
    exact ⟨Sum.elim id id i⟩
  let I := quaternionicContentBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
  obtain ⟨hr, ℓ, h, gap⟩ := selected_absolute_gap I h23
    (originalQuaternionicFullWeightBasis p q) (originalQuaternionicFull_rootSystem_range p q)
    i₀ Λ hχ hout
  obtain ⟨f, ⟨hf, rows, spec⟩, _⟩ :=
    fine_coordinates α β hα hβ X μ hX hlow hμ h23 i₀ hr
  by_contra hn
  have bound := siegel_boundary α β hα hβ X μ hX hlow hμ h23 i₀ hunit hr rows spec
    H hH hn (spec.avoids gap)
  have cut := selected_segments α β hα hβ X
    (parameter_stages α β hα hβ X μ hX hlow hμ h23 i₀)
  have hit := spec.small_crossing gap (quaternionicContentCoordinates_pos hα hβ) bound
    (no_separated_segment (P := originalQuaternionicSymplecticCartanPair p q)
      (quaternionicCompact_isLinearlyReductive p q) X hX hno hgood cut gap)
  obtain ⟨_, _, γ, η, ⟨o⟩⟩ := TailOrder.exists_order α β
  obtain ⟨x,lines,_,hJ,_⟩ :=
    proposition52_retained_constituent α β hα hβ X μ hX hlow hμ o hord hQuaternionicKS hf
  obtain ⟨F,hF⟩ := retained_moving_parameters α β hα hβ X μ h23 o x lines hJ
    spec gap bound hit
  exact hn (quaternionic_proposition53_first_level (hQuaternionicKS := hQuaternionicKS) α β hα hβ o X μ hX hlow hμ h23 H hH F hF)

end ClassicalFPP.SectionFive
