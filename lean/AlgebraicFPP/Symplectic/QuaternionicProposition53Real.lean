import AlgebraicFPP.Symplectic.QuaternionicProposition52Real
import ClassicalFPP.SectionFiveQuaternionicProposition53Transfer

/-! The deformation applied to the constituent identified in (12). -/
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
local notation "ho" => o.bounds hα hβ
local notation "a" => zeroLength γ
local notation "s" => retainedRank η (a)
local notation "m" => (a) - (s)
local notation "ht" => (retainedRank_bounds (ho).2.1 (ho).2.2).2.2
local notation "lam" => tailWeight η (ht)

include hX hlow hμ in
/-- Propositions 5.2 and 5.3 for the given module. For every ordering of
the residual axes the numerical hypotheses of Proposition 5.3 imply
indefiniteness on the first level. The identification of the inducing
factor and its lowest type are conclusions of Proposition 5.2. -/
theorem proposition53_real_parameter
    (hord : OrdinaryCorrespondenceStatement)
    (hKS : QuaternionicStandardIntertwinersStatement.{0})
    (hn : 0 < p + q)
    (Λ : (C).DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X)
    (hH : H.Nondegenerate) :
    ∃ f : CartanData, HasFineRows α β hα hβ X f ∧ RetainedConstituent α β hα hβ X μ o f ∧
      ∀ F : QuaternionicDeformationParameters (s) (m) (lam),
        ((f.restrict (retainedSet γ η)).orient o.swapped).Lines (lam) (m) F.exponents →
        IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q)
          (originalQuaternionicCompactWeightData p q) X) := by
  obtain ⟨f,hf,hJ⟩ :=
    proposition52_real_parameter α β hα hβ X μ hX hlow hμ o hord hKS hn Λ hχ
  refine ⟨f,hf,hJ,fun F hlines ↦ ?_⟩
  have rows : f.Rows (quaternionicContentCoordinates α β) := by
    obtain ⟨_,_,_,hr,_⟩ := hf
    exact hr
  have h23 := ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair p q)
  refine quaternionic_proposition53_first_level hKS α β hα hβ o X μ hX hlow hμ h23 H hH F ?_
  have h₀ : F.exponentsAt 0 = F.exponents := by
    funext i
    simp [QuaternionicDeformationParameters.exponentsAt]
  rw [h₀]
  exact retained_factor_of_lines α β hα hβ X μ hX hlow hμ h23 o hord hf rows _ hlines

end ClassicalFPP.SectionFive
