import ClassicalFPP.CompactBottomLayerCoefficientPairing
import ClassicalFPP.CompactBottomLayerLeviMultiplicity

noncomputable section

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.PairModule ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq κ] {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : PairModule.{u} Q.leviPair)
  (T : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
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

local instance coefficientHomRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance coefficientHomTargetAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

/-- The original normalized Levi average of a coefficient chain, regarded
as an equivariant map from the prescribed restricted compact type. -/
def compactBottomLayerAveragedCoefficientHom (q : Chains (N) (CY).V Q.degree) :
    letI := (Tr).coaction
    letI := cU
    Hom ℂ B (Tr).V (U) := by
  letI := (Tr).coaction
  letI := finiteDual (Tr).coaction hB
  letI := cU
  letI := tensor ℂ B (U) (Module.Dual ℂ (Tr).V)
  exact rightDualCoinvariantHomEquiv (W := (Tr).V) («U» := U)
    (Tr).coaction (cU) hB S hS j₀ hj₀
    ((CompactHecke.coinvariantRelations B _).mkQ
      ((TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) Z.V (TD).V).symm q))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The original Levi coefficient pairing is precisely the original
coefficient form evaluated on its normalized equivariant map. -/
theorem compactBottomLayerAveragedCoefficientHom_evaluation
    (hreal : P.AdjointDefinedOverReal)
    (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ)
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
    (a : U) (t : T.V) (q : Chains (N) (CY).V Q.degree) :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ a t
        (CompactHecke.averageAtTrivial S hS j₀ q) =
      Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a
        ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t) := by
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (TD).V := (TD).coaction
  letI : TauCeti.Comodule ℂ B Z.V := (VZ).coaction
  letI : TauCeti.Comodule ℂ B (VZ).V := (VZ).coaction
  letI : TauCeti.Comodule ℂ B (⋀[ℂ]^Q.degree (N)) := exteriorPowerComodule (cN) Q.degree
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  letI := tensor ℂ B (U) (Module.Dual ℂ (Tr).V)
  let r : Chains (N) (CY).V Q.degree →ₗ[ℂ] (U) ⊗[ℂ] Module.Dual ℂ (Tr).V :=
    (TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) Z.V (TD).V).symm.toLinearMap
  let L := (dualTensorHom ℂ T.V (U)).comp
    ((TensorProduct.comm ℂ (U) (Module.Dual ℂ T.V)).toLinearMap.comp r)
  have he : Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ a t =
      (Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a).comp
        ((LinearMap.applyₗ (R := ℂ) t).comp L) := by
    apply TensorProduct.ext'
    intro w c
    have hw : (Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ a t).comp
        (TensorProduct.mk ℂ (⋀[ℂ]^Q.degree (N)) (CY).V w) =
        ((Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a).comp
          ((LinearMap.applyₗ (R := ℂ) t).comp L)).comp
            (TensorProduct.mk ℂ (⋀[ℂ]^Q.degree (N)) (CY).V w) := by
      apply TensorProduct.ext'
      intro z t₀
      let z₀ : Z.V := z
      let η : (TD).V := t₀
      change Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ a t
          (w ⊗ₜ[ℂ] (z₀ ⊗ₜ[ℂ] η)) =
        Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a
          (L (w ⊗ₜ[ℂ] (z₀ ⊗ₜ[ℂ] η)) t)
      have hL : L (w ⊗ₜ[ℂ] (z₀ ⊗ₜ[ℂ] η)) t = η t • (w ⊗ₜ[ℂ] z₀) := by
        with_unfolding_all rfl
      have hp : Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a
          (η t • (w ⊗ₜ[ℂ] z₀)) =
          η t * Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a (w ⊗ₜ[ℂ] z₀) :=
        map_smul (Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a) (η t) _
      exact (Q.compactBottomLayerCoefficientEvaluation_tmul hC hB Z T hreal φ bZ a t w z₀ η).trans
        ((congrArg (Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a) hL).trans hp).symm
    exact LinearMap.congr_fun hw c
  let F : Hom ℂ B (Chains (N) (CY).V Q.degree) ((U) ⊗[ℂ] Module.Dual ℂ (Tr).V) :=
    tensorAssocInv (B := B) (X := ⋀[ℂ]^Q.degree (N)) (Y := (VZ).V) (Z := (TD).V)
  have hF : F.toLinearMap = r := by with_unfolding_all rfl
  have ha := CompactHecke.map_averageAtTrivial (V := Chains (N) (CY).V Q.degree)
    (W := (U) ⊗[ℂ] Module.Dual ℂ (Tr).V) S hS j₀ F q
  have ha' : r (CompactHecke.averageAtTrivial (V := Chains (N) (CY).V Q.degree) S hS j₀ q) =
      CompactHecke.averageAtTrivial (V := (U) ⊗[ℂ] Module.Dual ℂ (Tr).V) S hS j₀ (r q) := by
    with_unfolding_all simpa only [hF] using ha
  have hm := rightDualCoinvariantHomEquiv_mkQ (W := (Tr).V) («U» := U)
    (Tr).coaction (cU) hB S hS j₀ hj₀ (r q)
  have hmap : (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap =
      L (CompactHecke.averageAtTrivial (V := Chains (N) (CY).V Q.degree) S hS j₀ q) := by
    exact hm.trans (congrArg (fun x ↦ dualTensorHom ℂ T.V (U)
      ((TensorProduct.comm ℂ (U) (Module.Dual ℂ T.V)) x)) ha'.symm)
  exact (LinearMap.congr_fun he (CompactHecke.averageAtTrivial S hS j₀ q)).trans
    (congrArg (Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ a)
      (LinearMap.congr_fun hmap t).symm)

end ClassicalFPP.ProperThetaStableParabolic

