import ClassicalFPP.CompactBottomLayerAveraging

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.PairModule ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "M" => Q.compactLieAtLeviGroup hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "H" => Q.compactLeviTangent hC
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "C" => P.k.comap Q.u.incl
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "hO" => Q.compactOppositeParabolicPair_adjoint hC hB
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "cW" => quotientAdjointComodule (H) (M) (HP) (hi) hB
local notation "jN" => LinearMap.comp (LinearEquiv.toLinearMap (Q.compactLeviQuotientSplit hC))
  (LinearMap.inr ℂ (C) (N))

variable (Z : PairModule.{u} Q.leviPair)
  (T : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local instance coefficientPairingRestrictedFinite :
    FiniteDimensional ℂ (restrictCompact (Q.compactLiePairRestriction hC) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "VZ" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "UM" => StableSubmodule.asPairModule (Q.oppositeInducedCompactSubmodule hC Z)
local notation "TD" => finiteDualModule hB (restrictCompact (Q.compactLiePairRestriction hC) T)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

section HermitianEvaluation

variable (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))

local notation "Tr" => restrictCompact (Q.compactLiePairRestriction hC) T
local notation "gZ" => Q.compactBottomLayerGeneratorComoduleHom hC hB Z
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

/-- The original Levi coefficient pairing, with the prescribed finite
contragredient evaluated at the compact-type vector. -/
def compactBottomLayerCoefficientEvaluation
    (a : Q.CompactOppositeDeterminantLeviSpace hC hB Z) (t : T.V) :
    Chains (N) (CY).V Q.degree →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    ((TensorProduct.map ((bS) a) (LinearMap.applyₗ (R := ℂ) t)).comp
      (TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) Z.V (TD).V).symm.toLinearMap)

theorem compactBottomLayerCoefficientEvaluation_tmul
    (a : Q.CompactOppositeDeterminantLeviSpace hC hB Z) (t : T.V)
    (w : ⋀[ℂ]^Q.degree (N)) (z : Z.V) (t₀ : (TD).V) :
    Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ a t
      (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀)) = t₀ t * (bS) a (w ⊗ₜ[ℂ] z) := by
  simp only [compactBottomLayerCoefficientEvaluation, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul]
  change (bS) a (w ⊗ₜ[ℂ] z) * t₀ t = t₀ t * (bS) a (w ⊗ₜ[ℂ] z)
  exact mul_comm _ _

variable (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
  (Q.ambientPairConjugation hreal))

local notation "HU" => Q.oppositeInducedCompactHermitianForm hC Z hreal HA
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "HD" => restrictedHermitianDual (UM) (γ) hB (hM)
local notation "bH" => InvariantHermitianForm.toDualMorphism (HU) hB (hM)
local notation "YH" => tensorProduct (HD) (TD) hB
local notation "εφ" => Q.compactLeviOppositeDualDeterminant hC hB φ
local notation "FH" => Q.compactBottomLayerAbsoluteDualityHom hC hB Z T (HD) (bH) D hD i₀ h₀ (εφ)

/-- Actual Hermitian-dual coefficient evaluation on an inducing generator,
including the original finite contragredient factor. -/
def compactBottomLayerHermitianTensorEvaluation (v : Z.V) (t : T.V) : (YH).V →ₗ[ℂ] ℂ where
  toFun y := restrictedHermitianEvaluation (UM) (γ) hB (hM)
    (tensorDualEval hB (Tr) (HD) y t) ((gZ) v)
  map_add' a b := by simp only [map_add, LinearMap.add_apply]
  map_smul' a b := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]

theorem compactBottomLayerHermitianTensorEvaluation_tmul
    (v z : Z.V) (t : T.V) (t₀ : (TD).V) :
    Q.compactBottomLayerHermitianTensorEvaluation hC hB Z T hreal v t
      (linearMap (bH) ((gZ) z) ⊗ₜ[ℂ] t₀) =
      t₀ t * (HU).toForm ((gZ) v) ((gZ) z) := by
  change restrictedHermitianEvaluation (UM) (γ) hB (hM)
    (tensorDualEval hB (Tr) (HD) (linearMap (bH) ((gZ) z) ⊗ₜ[ℂ] t₀) t) ((gZ) v) = _
  rw [tensorDualEval_tmul, map_smul]
  change t₀ t * restrictedHermitianEvaluation (UM) (γ) hB (hM)
    (linearMap (bH) ((gZ) z)) ((gZ) v) = _
  rw [InvariantHermitianForm.toDualMorphism_evaluation]

private def averagingCochainEvaluation {E V : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (v : Fin n → E) : Cochain E V n →ₗ[ℂ] V where
  toFun a := a v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The exact scalar evaluation of determinant contraction used in the
Hermitian transpose, on the actual conjugated nilradical arguments. -/
def compactBottomLayerContractionEvaluation (y : Fin Q.degree → N) (v : Z.V) (t : T.V) :
    Chains (W) (Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ⊗[ℂ] (YH).V) Q.degree →ₗ[ℂ] ℂ :=
  (Q.compactBottomLayerHermitianTensorEvaluation hC hB Z T hreal v t).comp
    ((averagingCochainEvaluation (fun i ↦ (H).toSubmodule.mkQ ((γ).lie ((y i).val.val : P.k)))).comp
      (determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree))

/-- Once the actual inducing generators have their established Levi-form
normalization, contraction of every original coefficient chain is exactly
the original Levi coefficient evaluation. -/
theorem compactBottomLayerCoefficientContraction_eq
    (hbase : ∀ v z : Z.V, (HU).toForm ((gZ) v) ((gZ) z) = bZ.toForm v z)
    (y : Fin Q.degree → N) (v : Z.V) (t : T.V) :
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    letI := rationalChainComodule (cW)
      (determinantCoefficientComodule (cW) (YH).coaction hB (Module.finrank ℂ (W))) Q.degree
    (Q.compactBottomLayerContractionEvaluation hC hB Z T hreal y v t).comp ((FH) Q.degree).toLinearMap =
      Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
        (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) t := by
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  letI := rationalChainComodule (cW)
    (determinantCoefficientComodule (cW) (YH).coaction hB (Module.finrank ℂ (W))) Q.degree
  apply TensorProduct.ext'
  intro w c
  have hc :
      ((Q.compactBottomLayerContractionEvaluation hC hB Z T hreal y v t).comp ((FH) Q.degree).toLinearMap).comp
          (TensorProduct.mk ℂ (⋀[ℂ]^Q.degree (N)) (CY).V w) =
        (Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
          (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) t).comp
          (TensorProduct.mk ℂ (⋀[ℂ]^Q.degree (N)) (CY).V w) := by
    apply TensorProduct.ext'
    intro z₀ t₁
    let z : Z.V := z₀
    let t₀ : (TD).V := t₁
    change Q.compactBottomLayerContractionEvaluation hC hB Z T hreal y v t
        (((FH) Q.degree) (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀))) = _
    have hf := Q.compactBottomLayerAbsoluteDualityHom_tmul hC hB Z T (HD) (bH)
      D hD i₀ h₀ (εφ) Q.degree w z t₀
    refine (congrArg (Q.compactBottomLayerContractionEvaluation hC hB Z T hreal y v t) hf).trans ?_
    change Q.compactBottomLayerHermitianTensorEvaluation hC hB Z T hreal v t
      (determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
        (exteriorPower.map Q.degree (jN) w ⊗ₜ[ℂ]
          ((εφ).symm 1 ⊗ₜ[ℂ]
            (linearMap (bH) ((gZ) z) ⊗ₜ[ℂ] t₀)))
        (fun i ↦ (H).toSubmodule.mkQ ((γ).lie ((y i).val.val : P.k)))) = _
    let coefficient : (YH).V := linearMap (bH) ((gZ) z) ⊗ₜ[ℂ] t₀
    let aChain := exteriorPower.map Q.degree (jN) w ⊗ₜ[ℂ] ((εφ).symm 1 ⊗ₜ[ℂ] coefficient)
    let evaluation := Q.compactBottomLayerHermitianTensorEvaluation hC hB Z T hreal v t
    let scalar : ℂ := conj (φ (exteriorPower.ιMulti ℂ Q.degree y)) * φ w
    have hd := (congrArg (fun arguments : Fin Q.degree → W ↦
        determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree aChain arguments)
      (Q.compactOppositeNilradical_quotient_pairConjugation_args hC hreal Q.degree y)).trans
        (Q.compactLeviOppositeContraction_relative_apply hC hB φ w y coefficient)
    refine (congrArg evaluation hd).trans ?_
    calc
      evaluation (scalar • coefficient) = scalar * evaluation coefficient := evaluation.map_smul _ _
      _ = scalar * (t₀ t * (HU).toForm ((gZ) v) ((gZ) z)) :=
        congrArg (fun a : ℂ ↦ scalar * a)
          (Q.compactBottomLayerHermitianTensorEvaluation_tmul hC hB Z T hreal HA v z t t₀)
      _ = scalar * (t₀ t * bZ.toForm v z) :=
        congrArg (fun a : ℂ ↦ scalar * (t₀ t * a)) (hbase v z)
      _ = t₀ t * (bS) (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) (w ⊗ₜ[ℂ] z) := by
        change scalar * (t₀ t * bZ.toForm v z) = t₀ t * lineTensorHermitianForm φ bZ.toForm
            (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) (w ⊗ₜ[ℂ] z)
        exact (mul_left_comm scalar (t₀ t) (bZ.toForm v z)).trans
          (congrArg (fun a : ℂ ↦ t₀ t * a)
            (lineTensorHermitianForm_tmul φ bZ.toForm
              (exteriorPower.ιMulti ℂ Q.degree y) w v z).symm)
      _ = _ := (Q.compactBottomLayerCoefficientEvaluation_tmul hC hB Z T hreal φ bZ
        (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) t w z t₀).symm
  exact LinearMap.congr_fun hc c

/-- A precise normalized averaged coefficient pairing. Both averages are
the actual normalized rational averages on the displayed source and target. -/
def HasNormalizedAveragedCoefficientPairing : Prop :=
  letI := rationalChainComodule (cN) (CY).coaction Q.degree
  letI := rationalChainComodule (cW)
    (determinantCoefficientComodule (cW) (YH).coaction hB (Module.finrank ℂ (W))) Q.degree
  ∀ (y : Fin Q.degree → N) (v : Z.V) (t : T.V) (z : Chains (N) (CY).V Q.degree),
    Q.compactBottomLayerContractionEvaluation hC hB Z T hreal y v t
      (CompactHecke.averageAtTrivial D hD i₀ (((FH) Q.degree) z)) =
      Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
        (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) t (CompactHecke.averageAtTrivial D hD i₀ z)

/-- Equivariance transfers the entire normalized average to the original
coefficient space, where the proved scalar identity applies. -/
theorem hasNormalizedAveragedCoefficientPairing_of_generator
    (hbase : ∀ v z : Z.V, (HU).toForm ((gZ) v) ((gZ) z) = bZ.toForm v z) :
    Q.HasNormalizedAveragedCoefficientPairing hC hB Z T D hD i₀ h₀ hreal φ bZ HA := by
  letI := rationalChainComodule (cN) (CY).coaction Q.degree
  letI := rationalChainComodule (cW)
    (determinantCoefficientComodule (cW) (YH).coaction hB (Module.finrank ℂ (W))) Q.degree
  intro y v t z
  have ha := Q.compactBottomLayerAbsoluteDualityHom_average hC hB Z T (HD) (bH)
    D hD i₀ h₀ (εφ) Q.degree z
  have hc := LinearMap.congr_fun
    (Q.compactBottomLayerCoefficientContraction_eq hC hB Z T D hD i₀ h₀ hreal φ bZ HA hbase y v t)
    (CompactHecke.averageAtTrivial D hD i₀ z)
  exact (congrArg (Q.compactBottomLayerContractionEvaluation hC hB Z T hreal y v t) ha.symm).trans hc

/-- One actual opposite-induced form works simultaneously for every finite
compact type and every determinant coordinate. The inducing form may be indefinite. -/
theorem exists_normalizedAveragedBottomLayerCoefficientPairing
    [EnoughProjectives (PairModule.{u} (Q.compactOppositeParabolicPair hC hB))]
    [EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC))] :
    ∃ HA₀ : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ (T₀ : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T₀.V]
        (φ₀ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ),
        Q.HasNormalizedAveragedCoefficientPairing hC hB Z T₀ D hD i₀ h₀ hreal φ₀ bZ HA₀ := by
  obtain ⟨HA₀, hbase⟩ := Q.exists_compactBottomLayerGeneratorHermitianForm hC hB Z hreal bZ
  refine ⟨HA₀, ?_⟩
  intro T₀ _ φ₀
  apply Q.hasNormalizedAveragedCoefficientPairing_of_generator hC hB Z T₀ D hD i₀ h₀ hreal φ₀ bZ HA₀
  intro v z
  with_unfolding_all exact hbase v z

end HermitianEvaluation

end ClassicalFPP.ProperThetaStableParabolic
