import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFiveQuaternionicResidualSelectedFamily
import ClassicalFPP.SectionFiveConclusion

/-! Proposition 5.3 for the residual factor of the given representation. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1200000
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

/-- In the setting of the intermediate Levi of Section 3, the exponents
of Proposition 5.3 imply indefiniteness on the first noncompact level.
Either compact row may have the longer zero tail. The identification
of the residual factor is specified at the initial
parameter. It is independent of the choice of the detecting type. -/
theorem quaternionic_proposition53_first_level
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    {u w : ℕ} {γ : Weight u} {η : Weight w} (o : TailOrder α β γ η)
    (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
    (μ : CompactType K[p,q]) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
    (hlow : (D[p,q]).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
    (hμ : (D[p,q]).IsHighestWeight μ (originalQuaternionicRowWeight p q α β))
    (h23 : ABPTV.Theorem23Statement (P[p,q]))
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate)
    (F : QuaternionicDeformationParameters (retainedRank η (zeroLength γ))
      (zeroLength γ - retainedRank η (zeroLength γ))
      (tailWeight η (retainedRank_bounds (o.bounds hα hβ).2.1 (o.bounds hα hβ).2.2).2.2))
    (hfactor : HasRetainedFactor α β hα hβ X μ h23 o (F.exponentsAt 0)) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) (D[p,q]) X) := by
  refine retained_first_level α β hα hβ X μ hlow hμ h23 o H hH ?_ F hfactor
  intro hlam E hs δ hδ hmult
  exact quaternionicResidualSelectedFamily (hQuaternionicKS := hQuaternionicKS) _ _ _ hlam E hs δ hδ hmult

end ClassicalFPP.SectionFive
