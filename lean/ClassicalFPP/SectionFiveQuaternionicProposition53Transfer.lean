import ClassicalFPP.SectionFiveQuaternionicResidualSelectedFamily
import ClassicalFPP.SectionFiveConclusion

/-! Proposition 5.3 for the residual factor of the given representation. -/

noncomputable section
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
    {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    {u w : ℕ} {γ : Weight u} {η : Weight w} (o : TailOrder α β γ η)
    {V : Type} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction (P[p,q]) V)
    (μ : CompactType K[p,q]) (hX : X.IsIrreducible)
    (hlow : (D[p,q]).IsLowest X.compactAction μ)
    (hμ : (D[p,q]).IsHighestWeight μ (originalQuaternionicRowWeight p q α β))
    (h23 : Theorem23Statement (P[p,q]))
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (F : QuaternionicDeformationParameters (retainedRank η (zeroLength γ))
      (zeroLength γ - retainedRank η (zeroLength γ))
      (tailWeight η (retainedRank_bounds (o.bounds hα hβ).2.1 (o.bounds hα hβ).2.2).2.2))
    (hfactor : HasRetainedFactor α β hα hβ X μ h23 o (F.exponentsAt 0)) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel (D[p,q])) := by
  refine retained_first_level α β hα hβ X μ hlow hμ h23 o H hH ?_ F hfactor
  intro hlam E hs δ hδ hmult
  exact quaternionicResidualSelectedFamily _ _ _ hlam E hs δ hδ hmult

end ClassicalFPP.SectionFive
