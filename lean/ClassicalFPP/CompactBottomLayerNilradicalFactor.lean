import ClassicalFPP.CompactBottomLayerCoefficientHom
import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.RationalMultiplicityPrecomp
import ClassicalFPP.CompactBottomLayerLeviMultiplicity

noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq κ] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "N" => Q.compactOppositeNilradical
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "Tr" => restrictCompact (Q.compactLiePairRestriction hC) T
local notation "TD" => finiteDualModule hB (Tr)
local notation "VZ" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z

local instance nilradicalFactorRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance nilradicalFactorTargetAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

private theorem reassociate_thirdMap
    {M₁ M₂ M₃ M₄ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup M₃] [Module ℂ M₃] [AddCommGroup M₄] [Module ℂ M₄]
    (p : M₃ →ₗ[ℂ] M₄) (q : M₁ ⊗[ℂ] (M₂ ⊗[ℂ] M₃)) :
    (TensorProduct.assoc ℂ M₁ M₂ M₄).symm
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id p) q) =
      TensorProduct.map LinearMap.id p ((TensorProduct.assoc ℂ M₁ M₂ M₃).symm q) := by
  simpa only [TensorProduct.map_id] using
    (TensorProduct.map_map_assoc_symm
      (LinearMap.id : M₁ →ₗ[ℂ] M₁) (LinearMap.id : M₂ →ₗ[ℂ] M₂) p q).symm

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "ρT" => LinearMap.comp (LieHom.toLinearMap (Representations.action (OT)))
  (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))
local notation "pT" => Submodule.mkQ (actionCoinvariantRelations (ρT))

local instance nilradicalFactorQuotientAddCommGroup : AddCommGroup (QT) :=
  Submodule.Quotient.addCommGroup _

local instance nilradicalFactorTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance nilradicalFactorQuotientFinite : FiniteDimensional ℂ (QT) :=
  inferInstanceAs (FiniteDimensional ℂ ((OT).V ⧸ actionCoinvariantRelations (ρT)))

/-- Restriction of the Lie action to the compact opposite parabolic
leaves the rational action of the compact Levi group unchanged. -/
theorem compactOppositeTypeCoefficient_coaction :
    (OT).coaction = (Tr).coaction :=
  restrictLieFunctor_coaction (P := Q.compactLieAtLeviGroup hC)
    (Q := Q.compactOppositeParabolicPair hC hB)
    (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl))
    (Q.compactOppositeParabolicPair_inclusion hC hB)
    (Q.compactOppositeParabolicPair_adjoint hC hB) (Tr)

private theorem typeCoefficient_nilradical_atPoint (p : B →ₐ[ℂ] ℂ) (x : N) (v : (OT).V) :
    atPoint p (OT).coaction ((ρT) x v) =
      (ρT) (atPoint p (cN) x) (atPoint p (OT).coaction v) := by
  have hx : atPoint p (Q.compactOppositeParabolicPair hC hB).adjoint
      ((LieSubalgebra.incl (Q.compactOppositeNilradical)) x) =
      (LieSubalgebra.incl (Q.compactOppositeNilradical)) (atPoint p (cN) x) :=
    atPoint_natural p
      (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))
      (Q.compactOppositeNilradicalIncl_colinear hC hB) x
  exact ((OT).atPoint_action p (LieSubalgebra.incl (Q.compactOppositeNilradical) x) v).trans
    (congrArg (fun y ↦ (OT).action y (atPoint p (OT).coaction v)) hx)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 700000 in
/-- The averaged coefficient obtained from the dual of the actual
nilradical quotient is precisely the established Levi multiplicity morphism
precomposed with that quotient. -/
theorem compactBottomLayerAveragedCoefficientHom_nilradicalQuotient :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    letI : TauCeti.Comodule ℂ B (QT) := cQT
    letI := Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z
    letI : TauCeti.Comodule ℂ B
        (Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree) :=
      rationalChainComodule (cN) (Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z) Q.degree
    ∀ (q : Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree),
      (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (pT).dualMap) q)).toLinearMap =
        ((Q.compactOppositeTopDualHomEquiv hC hB T Z S hS j₀ hj₀
          ((CompactHecke.coinvariantRelations B _).mkQ q)).toLinearMap).comp (pT) := by
  let restrictedTypeCoaction : TauCeti.Comodule ℂ B T.V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B T.V := restrictedTypeCoaction
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (QT) := cQT
  letI := finiteDual restrictedTypeCoaction hB
  letI := finiteDual (cQT) hB
  letI : TauCeti.Comodule ℂ B (VZ).V := (VZ).coaction
  letI := exteriorPowerComodule (cN) Q.degree
  letI := Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z
  letI : TauCeti.Comodule ℂ B
      (Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree) :=
    rationalChainComodule (cN) (Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z) Q.degree
  letI := tensor ℂ B (U) (Module.Dual ℂ T.V)
  letI := tensor ℂ B (U) (Module.Dual ℂ (QT))
  intro q
  have hOT := Q.compactOppositeTypeCoefficient_coaction hC hB T
  let quotientMorphism : Hom ℂ B T.V (QT) :=
    homAlongCoaction («U» := T.V) (V := QT) hOT (Eq.refl (cQT))
      (actionCoinvariantProjection (cN) (OT).coaction (ρT) hB
        (Q.typeCoefficient_nilradical_atPoint hC hB T))
  have hquot : quotientMorphism.toLinearMap = pT := rfl
  let x := (TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) (VZ).V (Module.Dual ℂ (QT))).symm q
  have hassoc :
      (TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) (VZ).V (Module.Dual ℂ T.V)).symm
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (pT).dualMap) q) =
        TensorProduct.map LinearMap.id (pT).dualMap x := by
    exact reassociate_thirdMap
      (show Module.Dual ℂ (QT) →ₗ[ℂ] Module.Dual ℂ T.V from (pT).dualMap) q
  have htensor : TensorProduct.map LinearMap.id quotientMorphism.toLinearMap.dualMap x =
      (TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) (VZ).V (Module.Dual ℂ T.V)).symm
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (pT).dualMap) q) := by
    change TensorProduct.map LinearMap.id (pT).dualMap x = _
    exact hassoc.symm
  have hleft :
      (rightDualCoinvariantHomEquiv (W := T.V) («U» := U) restrictedTypeCoaction (cU) hB S hS j₀ hj₀
        ((CompactHecke.coinvariantRelations B _).mkQ
          (TensorProduct.map LinearMap.id quotientMorphism.toLinearMap.dualMap x))).toLinearMap =
      (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (pT).dualMap) q)).toLinearMap := by
    exact congrArg (fun y : (U) ⊗[ℂ] Module.Dual ℂ T.V ↦
      (rightDualCoinvariantHomEquiv (W := T.V) («U» := U) restrictedTypeCoaction (cU)
        hB S hS j₀ hj₀ ((CompactHecke.coinvariantRelations B _).mkQ y)).toLinearMap) htensor
  have hright :
      (rightDualCoinvariantHomEquiv (cQT) (cU) hB S hS j₀ hj₀
        ((CompactHecke.coinvariantRelations B _).mkQ x)).toLinearMap =
      (Q.compactOppositeTopDualHomEquiv hC hB T Z S hS j₀ hj₀
        ((CompactHecke.coinvariantRelations B _).mkQ q)).toLinearMap := rfl
  have h := rightDualCoinvariantHomEquiv_precomp_mkQ restrictedTypeCoaction (cQT) (cU)
    hB S hS j₀ hj₀ quotientMorphism x
  exact hleft.symm.trans (h.trans
    (congrArg₂ (fun (k : (QT) →ₗ[ℂ] (U)) (p : T.V →ₗ[ℂ] (QT)) ↦ k.comp p)
      hright hquot))


end ClassicalFPP.ProperThetaStableParabolic
