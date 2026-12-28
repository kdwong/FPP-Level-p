import ClassicalFPP.CompactBottomLayerCoefficientHom
import ClassicalFPP.CompactTypeQuotientDual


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

local instance topCoefficientRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance topCoefficientTargetAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "OTD" => Q.compactOppositeTypeDualCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "ρT" => LinearMap.comp (LieHom.toLinearMap (Representations.action (OT)))
  (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))
local notation "pT" => Submodule.mkQ (actionCoinvariantRelations (ρT))
local notation "ICY" => Q.compactOppositeNilradicalInvariants hC hB (CY)
local notation "cICY" => Q.compactOppositeNilradicalInvariantCoaction hC hB (CY)
local notation "cQDual" => Q.compactOppositeLeviCoinvariantDualCoaction hC hB T Z

local instance topCoefficientTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

/-- Inclusion of the actual nilradical-invariant determinant coefficient
into the original complete exterior coefficient is rational equivariant. -/
def compactOppositeTopInvariantInclusion (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB)) :
    letI := rationalChainComodule (cN) (Q.compactOppositeNilradicalInvariantCoaction hC hB Y) Q.degree
    letI := rationalChainComodule (cN) Y.coaction Q.degree
    Hom ℂ B (Chains (N) (Q.compactOppositeNilradicalInvariants hC hB Y) Q.degree)
      (Chains (N) Y.V Q.degree) := by
  letI := Q.compactOppositeNilradicalInvariantCoaction hC hB Y
  letI := Y.coaction
  let f : Hom ℂ B (Q.compactOppositeNilradicalInvariants hC hB Y) Y.V :=
    ⟨(Q.compactOppositeNilradicalInvariants hC hB Y).subtype,
      Q.compactOppositeNilradicalInvariants_colinear hC hB Y⟩
  exact exteriorCoefficientHom (cN) (Q.compactOppositeNilradicalInvariantCoaction hC hB Y)
    Y.coaction f Q.degree

/-- The established type-dual and invariant-factorization correspondences,
followed by actual coefficient inclusion, give the transpose of the original
nilradical quotient on COMPLETE tensor representatives. -/
theorem compactOppositeTopTypeDual_projection :
    letI : TauCeti.Comodule ℂ B
        (Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree) :=
      rationalChainComodule (cN) (cQDual) Q.degree
    letI : TauCeti.Comodule ℂ B (Chains (N) (ICY) Q.degree) :=
      rationalChainComodule (cN) (cICY) Q.degree
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    ∀ q : Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree,
      CompactHecke.coinvariantMap (Q.compactOppositeTopInvariantInclusion hC hB (CY))
        (Q.compactOppositeTopInvariantTensorEquiv hC hB (OTD) Z
          (Q.compactOppositeTopTypeDualEquiv hC hB T Z
            ((CompactHecke.coinvariantRelations B _).mkQ q))) =
      compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
        (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (pT).dualMap) q) := by
  letI : TauCeti.Comodule ℂ B
      (Chains (N) ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) Q.degree) :=
    rationalChainComodule (cN) (cQDual) Q.degree
  letI : TauCeti.Comodule ℂ B (Chains (N) (ICY) Q.degree) :=
    rationalChainComodule (cN) (cICY) Q.degree
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  intro q
  let eD := Q.compactOppositeTypeCoinvariantDualEquiv hC hB T
  let eF := Q.compactOppositeTensorNilradicalInvariantsEquiv hC hB (OTD) Z
  let L := ((eD.lTensor (VZ).V).lTensor (⋀[ℂ]^Q.degree (N))).toLinearMap
  let M := (eF.lTensor (⋀[ℂ]^Q.degree (N))).toLinearMap
  let inclusion := Q.compactOppositeTopInvariantInclusion hC hB (CY)
  let fullCoefficient := inclusion.toLinearMap.comp (M.comp L)
  let ordinaryCoefficient := TensorProduct.map (LinearMap.id : (⋀[ℂ]^Q.degree (N)) →ₗ[ℂ] _)
    (TensorProduct.map (LinearMap.id : (VZ).V →ₗ[ℂ] _) (pT).dualMap)
  have hraw : fullCoefficient = ordinaryCoefficient := by
    apply TensorProduct.ext'
    intro w c
    have hw : fullCoefficient.comp (TensorProduct.mk ℂ (⋀[ℂ]^Q.degree (N))
        ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) w) =
        ordinaryCoefficient.comp (TensorProduct.mk ℂ (⋀[ℂ]^Q.degree (N))
          ((VZ).V ⊗[ℂ] Module.Dual ℂ (QT)) w) := by
      apply TensorProduct.ext'
      intro z φ
      have hη : (show Module.Dual ℂ T.V from (eD φ).val) =
          (show Module.Dual ℂ T.V from (pT).dualMap φ) := by
        apply LinearMap.ext
        intro t
        exact Q.compactOppositeTypeCoinvariantDualEquiv_evaluation hC hB T φ t
      change w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] (eD φ).val) = w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] (pT).dualMap φ)
      exact congrArg (fun η : Module.Dual ℂ T.V ↦ w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] η)) hη
    exact LinearMap.congr_fun hw c
  have hforward : CompactHecke.coinvariantMap inclusion
      (Q.compactOppositeTopInvariantTensorEquiv hC hB (OTD) Z
        (Q.compactOppositeTopTypeDualEquiv hC hB T Z
          ((CompactHecke.coinvariantRelations B _).mkQ q))) =
      compactAbsoluteChainProjection (cN) (CY).coaction Q.degree (fullCoefficient q) := rfl
  exact hforward.trans (congrArg (compactAbsoluteChainProjection (cN) (CY).coaction Q.degree)
    (LinearMap.congr_fun hraw q))


end ClassicalFPP.ProperThetaStableParabolic
