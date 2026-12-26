import ClassicalFPP.SelectedRelativeIrreducible
import ClassicalFPP.SectionFiveQuaternionicProposition53Transfer
import ClassicalFPP.SectionFiveSiegelParameters
import ClassicalFPP.SectionFiveRetainedParameters
import ClassicalFPP.SectionFiveParameterStages

/-! The quaternionic symplectic case of Theorem 1.1. -/

noncomputable section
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

variable {R : QuaternionicParameterRelation} {U : SiegelParameterRelation}
variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalQuaternionicSymplecticCartanPair p q) V)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : X.IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest X.compactAction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))

local notation "C" => quaternionicContentCompatiblePositiveCartan α β hα hβ

include hX hlow hμ in
/-- The conclusion of Section 5 for either ordering of the compact rows.
The hypotheses on the correspondence and on unitary groups are uniform
in the lowest type, the infinitesimal character and the parabolic. -/
theorem original_sectionFiveConclusion
    (hfine : FineCharacterStatement R) (hstage : SingularizationStatement (P[p,q]))
    (hsiegel : SiegelRestrictionStatement R U) (hunit : UnitaryParameterStatement U)
    (hzero : ZeroFactorStatement R) (hord : OrdinaryCorrespondenceStatement R)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (Λ : (C).DominantRealParameter) (hχ : X.HasInfinitesimalCharacter Λ.centralCharacter)
    (hno : ¬ X.HasProperWeaklyGoodRangeRealization) (hout : Λ.OutsideFPP)
    (hgood : ∀ (B : Type) [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic (P[p,q]) B), GoodRangeInductionIrreducibilityStatement Q) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel (D[p,q])) := by
  have h23 := theorem23 (originalQuaternionicSymplecticCartanPair p q)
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
  obtain ⟨f, hf, rows, spec⟩ :=
    fine_coordinates α β hα hβ X μ hX hlow hμ h23 i₀ hfine hr
  by_contra hn
  have bound := siegel_boundary α β hα hβ X μ hX hlow hμ h23 i₀ hsiegel hunit hf
    H hH hn (spec.avoids gap)
  have cut := selected_segments α β hα hβ X
    (parameter_stages α β hα hβ X μ hX hlow hμ h23 i₀ hstage)
  have hit := spec.small_crossing gap (quaternionicContentCoordinates_pos hα hβ) bound
    (no_separated_segment X hX hno hgood cut gap)
  obtain ⟨_, _, γ, η, ⟨o⟩⟩ := TailOrder.exists_order α β
  obtain ⟨F, hF⟩ := retained_parameters α β hα hβ X μ hX hlow hμ h23 o hzero hord hf rows
    spec gap bound hit
  exact hn (quaternionic_proposition53_first_level α β hα hβ o X μ hX hlow hμ h23 H hH F hF)

end ClassicalFPP.SectionFive
