import AlgebraicFPP.Symplectic.ChamberStepsInjective
import AlgebraicFPP.Symplectic.QuaternionicChamberCriterion
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberEndStep
import AlgebraicFPP.Symplectic.ChamberExchangeStep
import ClassicalFPP.SectionFiveQuaternionicRationalGallery

/-! Injectivity on the detecting type along the remaining chamber crossings. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Quaternion DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "Ray" => Set.Ici (0 : ℝ)
set_option maxHeartbeats 1350000 in
/-- For every regular family with the prescribed rank-one restrictions,
the product of the factors outside the central Levi is injective on the
multiplicity space of the detecting type. -/
theorem quaternionicChamber_detecting_injective : QuaternionicChamberCriterion :=
  fun n m ↦
  fun lam hlam F hs δ hδ σ hAdmissible hDetectingShiftCases τ hτweight ↦
  fun KS hKSforward hKSlocality positiveChamber leviOpposite hPositiveBackward
    hLeviRemainingActive hChamberEvaluationInjective hChamberLowestMultiplicity hRootLowestNonzero t ↦
  Chamber.injective_of_active_steps (s := n + 1) (m := m) lam F δ hδ τ KS hKSforward
    positiveChamber leviOpposite hPositiveBackward hLeviRemainingActive hChamberEvaluationInjective
    hChamberLowestMultiplicity hRootLowestNonzero t
    (fun a b hreg p q hwall ↦
      Classical.byCases (p := Sum.elim id id p = Sum.elim id id q)
        (end_root_kernel n m lam hlam F hs δ hδ σ hAdmissible hDetectingShiftCases τ hτweight
          KS hKSlocality hChamberEvaluationInjective t a b hreg p q hwall)
        (exchange_root_kernel n m lam hlam F hs δ hδ σ hAdmissible hDetectingShiftCases τ hτweight
          KS hKSlocality hChamberEvaluationInjective t a b hreg p q hwall))

end ClassicalFPP.SectionFive
