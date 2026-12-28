import ClassicalFPP.CompactBottomLayerNilradicalFactor
import ClassicalFPP.CompactBottomLayerTopCoefficient
import ClassicalFPP.CompactOppositeTopCycles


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

local instance leviCorrespondenceRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance leviCorrespondenceTargetAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "OTD" => Q.compactOppositeTypeDualCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "ρT" => LinearMap.comp (LieHom.toLinearMap (Representations.action (OT)))
  (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))
local notation "pT" => Submodule.mkQ (actionCoinvariantRelations (ρT))
local notation "ICY" => Q.compactOppositeNilradicalInvariants hC hB (CY)
local notation "cICY" => Q.compactOppositeNilradicalInvariantCoaction hC hB (CY)
local notation "cQDual" => Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z

local instance leviCoefficientTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

open private compactMultiplicityCoefficient_coaction from ClassicalFPP.CompactBottomLayerCoefficientHom

private theorem reassociation_projection_eq
    {E F H : Type u} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup H] [Module ℂ H] [c₁ : TauCeti.Comodule ℂ B E]
    [c₂ : TauCeti.Comodule ℂ B F] [c₃ : TauCeti.Comodule ℂ B H]
    (c : TauCeti.Comodule ℂ B (F ⊗[ℂ] H)) (hc : c = tensor ℂ B F H)
    (x y : E ⊗[ℂ] (F ⊗[ℂ] H)) :
    letI := c
    letI := tensor ℂ B E F
    letI := tensor ℂ B E (F ⊗[ℂ] H)
    letI := tensor ℂ B (E ⊗[ℂ] F) H
    (CompactHecke.coinvariantRelations B _).mkQ x =
      (CompactHecke.coinvariantRelations B _).mkQ y →
    (CompactHecke.coinvariantRelations B _).mkQ ((TensorProduct.assoc ℂ E F H).symm x) =
      (CompactHecke.coinvariantRelations B _).mkQ ((TensorProduct.assoc ℂ E F H).symm y) := by
  subst c
  letI := tensor ℂ B F H
  letI := tensor ℂ B E F
  letI := tensor ℂ B E (F ⊗[ℂ] H)
  letI := tensor ℂ B (E ⊗[ℂ] F) H
  intro h
  exact congrArg (CompactHecke.coinvariantMap
    (tensorAssocInv (B := B) (X := E) (Y := F) (Z := H))) h

private theorem averagedCoefficientHom_eq_of_projection_eq :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    ∀ q q' : Chains (N) (CY).V Q.degree,
      compactAbsoluteChainProjection (cN) (CY).coaction Q.degree q =
          compactAbsoluteChainProjection (cN) (CY).coaction Q.degree q' →
      (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap =
        (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q').toLinearMap := by
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (VZ).V := (VZ).coaction
  letI := finiteDual (Tr).coaction hB
  letI := exteriorPowerComodule (cN) Q.degree
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  letI := tensor ℂ B (U) (Module.Dual ℂ (Tr).V)
  intro q q' hq
  have he := reassociation_projection_eq
    (E := ⋀[ℂ]^Q.degree (N)) (F := (VZ).V) (H := Module.Dual ℂ (Tr).V)
    (c₁ := exteriorPowerComodule (cN) Q.degree) (c₂ := (VZ).coaction)
    (c₃ := finiteDual (Tr).coaction hB) (CY).coaction
    (compactMultiplicityCoefficient_coaction Q hC hB Z T) q q' hq
  exact congrArg (fun x ↦
    (rightDualCoinvariantHomEquiv (W := (Tr).V) («U» := U)
      (Tr).coaction (cU) hB S hS j₀ hj₀ x).toLinearMap) he

private theorem topProjection_of_class_eq :
    letI : TauCeti.Comodule ℂ B
        (Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree) :=
      rationalChainComodule (cN) (cQDual) Q.degree
    letI : TauCeti.Comodule ℂ B (Chains (N) (ICY) Q.degree) :=
      rationalChainComodule (cN) (cICY) Q.degree
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    ∀ (qQ : Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree)
      (qI : Chains (N) (ICY) Q.degree),
      Q.compactOppositeTopInvariantTensorEquiv hC hB (OTD) Z
          (Q.compactOppositeTopTypeDualEquiv hC hB T Z
            ((CompactHecke.coinvariantRelations B _).mkQ qQ)) =
        (CompactHecke.coinvariantRelations B _).mkQ qI →
      CompactHecke.coinvariantMap (Q.compactOppositeTopInvariantInclusion hC hB (CY))
          ((CompactHecke.coinvariantRelations B _).mkQ qI) =
        compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
          (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (pT).dualMap) qQ) := by
  letI : TauCeti.Comodule ℂ B
      (Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree) :=
    rationalChainComodule (cN) (cQDual) Q.degree
  letI : TauCeti.Comodule ℂ B (Chains (N) (ICY) Q.degree) :=
    rationalChainComodule (cN) (cICY) Q.degree
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  intro qQ qI hG
  let includedClass : Q.compactOppositeTopInvariantCoinvariants hC hB (CY) →ₗ[ℂ]
      CompactHecke.RationalCoinvariants (C := B) (V := Chains (N) (CY).V Q.degree) :=
    CompactHecke.coinvariantMap (Q.compactOppositeTopInvariantInclusion hC hB (CY))
  have hsource := Q.compactOppositeTopTypeDual_projection hC hB Z T qQ
  have hmap := congrArg includedClass hG
  exact hmap.symm.trans hsource

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "eM" => PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
local notation "eO" => PairHecke.enoughProjectives S hS hSfin (Q.compactOppositeParabolicPair_preservesBracket hC hB)
local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)
local notation "K" => Q.compactOppositeNilradicalChainComplex hC hB (CY)
local notation "bU" => Q.compactBottomLayer_compactHomIsoNilradicalHomology hC hB
  D hD hDfin S hS hSfin i₀ h₀ T l hl h₁ Z Q.degree
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ l hl h₁

set_option maxHeartbeats 1200000 in
/-- The ORIGINAL averaged coefficient of every COMPLETE cycle is the
ACTUAL compact Levi multiplicity correspondence, precomposed with the
ACTUAL nilradical quotient of the prescribed compact type. -/
theorem compactBottomLayer_compactHomIsoLeviHom_coefficient :
    letI := eM; letI := eO
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    letI : TauCeti.Comodule ℂ B (QT) := cQT
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    ∀ (f : T ⟶ ((DB) Q.degree).obj (Q.oppositeInducedCompactSubmodule hC Z).asGK)
      (ξ : (K).cycles Q.degree),
      (bU).hom f = (K).homologyπ Q.degree ξ →
      ∀ q : Chains (N) (CY).V Q.degree,
      (K).iCycles Q.degree ξ = compactAbsoluteChainProjection (cN) (CY).coaction Q.degree q →
      (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap =
        ((Phi).hom f).toLinearMap.comp (pT) := by
  letI := eM
  letI := eO
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (QT) := cQT
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  letI : TauCeti.Comodule ℂ B (Chains (N) (ICY) Q.degree) :=
    rationalChainComodule (cN) (cICY) Q.degree
  letI : TauCeti.Comodule ℂ B
      (Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree) :=
    rationalChainComodule (cN) (cQDual) Q.degree
  intro f ξ hclass q hrep
  let eTop := Q.compactOppositeTopHomologyIso hC hB (CY) S hS j₀ hj₀
  let eFactor := Q.compactOppositeTopInvariantTensorEquiv hC hB (OTD) Z
  let eDual := Q.compactOppositeTopTypeDualEquiv hC hB T Z
  let eHom := Q.compactOppositeTopDualHomEquiv hC hB T Z S hS j₀ hj₀
  let qInv : Q.CompactOppositeTopDualCoinvariants hC hB T Z :=
    eDual.symm (eFactor.symm (eTop.inv ((bU).hom f)))
  let quotientData := Quotient.exists_rep qInv
  let qQ := quotientData.choose
  have hqQ := quotientData.choose_spec
  let cycleData := Q.compactOppositeTopHomologyIso_inv_cycle hC hB (CY) S hS j₀ hj₀ ξ
  let qI : Chains (N) (ICY) Q.degree := cycleData.choose
  have hIclass := cycleData.choose_spec.1
  have hIrep := cycleData.choose_spec.2
  have hG : eFactor (eDual ((CompactHecke.coinvariantRelations B _).mkQ qQ)) =
      (CompactHecke.coinvariantRelations B _).mkQ qI := by
    calc
      _ = eFactor (eDual qInv) := congrArg (fun x ↦ eFactor (eDual x)) hqQ
      _ = eTop.inv ((bU).hom f) :=
        (congrArg eFactor (eDual.apply_symm_apply (eFactor.symm (eTop.inv ((bU).hom f))))).trans
          (eFactor.apply_symm_apply (eTop.inv ((bU).hom f)))
      _ = eTop.inv ((K).homologyπ Q.degree ξ) := congrArg eTop.inv hclass
      _ = _ := hIclass
  let qT : Chains (N) (CY).V Q.degree :=
    TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (pT).dualMap) qQ
  let inclusion := Q.compactOppositeTopInvariantInclusion hC hB (CY)
  have hInc : (K).iCycles Q.degree ξ =
      CompactHecke.coinvariantMap inclusion ((CompactHecke.coinvariantRelations B _).mkQ qI) := hIrep
  have hprojection : compactAbsoluteChainProjection (cN) (CY).coaction Q.degree q =
      compactAbsoluteChainProjection (cN) (CY).coaction Q.degree qT := by
    have hsource := Q.topProjection_of_class_eq hC hB Z T qQ qI hG
    exact hrep.symm.trans (hInc.trans hsource)
  have hPhiOriginal : ((Phi).hom f).toLinearMap = (eHom qInv).toLinearMap := rfl
  have hPhi : (eHom ((CompactHecke.coinvariantRelations B _).mkQ qQ)).toLinearMap =
      ((Phi).hom f).toLinearMap :=
    (congrArg (fun x ↦ (eHom x).toLinearMap) hqQ).trans hPhiOriginal.symm
  exact (Q.averagedCoefficientHom_eq_of_projection_eq hC hB Z T S hS j₀ hj₀ q qT hprojection).trans
    ((Q.compactBottomLayerAveragedCoefficientHom_nilradicalQuotient hC hB Z T S hS j₀ hj₀ qQ).trans
      (congrArg (fun k ↦ k.comp (pT)) hPhi))


end ClassicalFPP.ProperThetaStableParabolic
