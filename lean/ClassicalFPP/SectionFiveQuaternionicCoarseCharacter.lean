import ClassicalFPP.SectionFiveQuaternionicFamilyTransport
import ClassicalFPP.SectionFiveQuaternionicFamilyParabolic
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.SectionFiveExchangeHighestCasimir
import ClassicalFPP.SectionFiveQuaternionicMovingReference
import ClassicalFPP.SectionFiveQuaternionicOrdinaryTensorFactorAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFiniteMultiplicity
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair
import ClassicalFPP.SectionFiveExchangeReverseFibre
import ClassicalFPP.SectionFiveExchangeLowestFrobenius
import ClassicalFPP.SectionFiveExchangeOrderedCasimir
import ClassicalFPP.SectionFiveQuaternionicEndLineCorrection
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation
import ClassicalFPP.SectionFiveQuaternionicProposition52
import ClassicalFPP.SectionFiveQuaternionicMovingActionCore
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionThreeSelectedQuotientForm
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLevi
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactPointSeparation
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMatrixTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveExchangeComplementCartan
import ClassicalFPP.SectionFiveExchangeAmbientCore
import ClassicalFPP.SectionFiveQuaternionicFirstEndCore
import ClassicalFPP.SectionFiveQuaternionicEndFrobeniusTypes
import ClassicalFPP.SectionFiveQuaternionicDefiningIrreducible
import ClassicalFPP.SectionFiveQuaternionicCompactFactorPoints
import ClassicalFPP.SectionFiveQuaternionicCompactness
import ClassicalFPP.SectionFiveQuaternionicProductDecompositionAllRanks
import ClassicalFPP.SectionFiveQuaternionicFactorHighestAllRanks
import ClassicalFPP.SectionFiveQuaternionicFrobeniusDetectingFactor
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymplecticAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductIntertwiners
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction
import ClassicalFPP.SectionFiveQuaternionicUntwistedHighestLift
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction
import ClassicalFPP.SectionFiveQuaternionicDetectedLocalTypes
import ClassicalFPP.RationalKillingFixed
import ClassicalFPP.RationalCompactGKModule
import TauCeti.Algebra.Lie.Sl2.Classification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylWeightMultiplicity
import ClassicalFPP.SymplecticFiniteDiagonalKilling
import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.OrdinaryInductionKernelTrace
import ClassicalFPP.OrdinaryInductionStages
import ClassicalFPP.SectionFourContentStagesRelativeData
import ClassicalFPP.SectionFourFilteredDeterminant
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourSplitFlagCrossings
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Module
import ClassicalFPP.TensorColinearFactor
import ClassicalFPP.SectionFiveInductionMultiplicity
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
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))



set_option maxHeartbeats 15000000 in
/-- The split trace differential on the coarse Levi defines a rational
character with trivial compact part. It restricts along the inclusion of
the fine parabolic to the prescribed continuous parameter. -/
theorem quaternionicOrdinary_exists_coarse_character (n m : ℕ) (c : Fin (n + 1) → ℝ) :
    let s := n + 1
    let g₀ := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
    let g := ℂ ⊗[ℝ] g₀
    let A₀ := Fin m ⊕ (Fin s ⊕ Fin s)
    let weights := quaternionicOrdinaryCanonicalSplitWeights s m
    let w := quaternionicOrdinaryCanonicalSplitEigenvalues s m
    let Φ := (quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (s + m)) (Fin s)) (signaturePlaneSign_square _ _)).trans
        (quaternionicOrdinaryCanonicalLieEquiv s m)
    let H (d : Fin s → ℝ) : g :=
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
    (∀ (d : Fin s → ℝ),
        (Φ (H d)).val = Matrix.diagonal (fun i ↦ (w d i : ℂ))) →
    (∀ (d : Fin s → ℝ)
        (v : quaternionicResidualOrdinaryParabolic s m d) (i j : A₀ ⊕ A₀),
        (Φ (quaternionicResidualOrdinaryLeviProjection s m d v).val).val i j =
          if w d i = w d j then (Φ v.val).val i j else 0) →
    let Df := quaternionicResidualOrdinaryParabolic s m (quaternionicResidualRegularParameters s)
    ∀ (fineInclusion : Df →ₗ⁅ℂ⁆ quaternionicResidualOrdinaryParabolic s m c),
    (∀ v, (fineInclusion v).val = v.val) →
    ∃ χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair,
      χ.value = 1 ∧ ∀ v : Df, χ.differential (fineInclusion v) =
        (quaternionicResidualOrdinaryStandardParameters s m 0 c).differential v := by
  classical
  intro s g₀ g A₀ weights w Φ H hSplitMatrix hProjectionEntry Df fineInclusion hval
  let d₀ := quaternionicResidualRegularParameters s
  let Lc := quaternionicResidualOrdinaryLevi s m c
  let Kc := quaternionicResidualOrdinaryLeviPair s m c
  let outerData := quaternionicResidualOrdinaryNormalizedData s m c
  let coarseAmbient := quaternionicLieCentralizerAmbientPair (s + m) s (H c)
  let coarseMatrixAction : Lc →ₗ⁅ℂ⁆ Matrix (A₀ ⊕ A₀) (A₀ ⊕ A₀) ℂ :=
    (LieAlgebra.Symplectic.sp A₀ ℂ).incl.comp (Φ.toLieHom.comp Lc.incl)
  let coarseTrace := centralizerTraceCharacter coarseMatrixAction
    (Matrix.diagonal (fun i ↦ (w c i : ℂ))) (fun v ↦
      (quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes s m c v).eq.symm)
  let half : ℂ →ₗ⁅ℂ⁆ ℂ :=
    { toLinearMap := (1 / 2 : ℂ) • LinearMap.id
      map_lie' := by
        intro v z
        simp [Ring.lie_def, mul_comm] }
  let coarseDifferential := half.comp coarseTrace
  have hCoarseDifferential (v : Lc) :
      coarseDifferential v = quaternionicSplitTraceDirection s m c v.val := by
    let E₀ := quaternionicSymplecticComplexification
      (signaturePlaneSign (Fin (s + m)) (Fin s)) (signaturePlaneSign_square _ _)
    have hs : E₀ (H c) = (quaternionicResidualSplitElement s m c).val := by
      change quaternionicSymplecticComplexificationMap _
        ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m c) = _
      rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
    have hTrace : Matrix.trace ((Φ (H c)).val * (Φ v.val).val) =
        Matrix.trace ((quaternionicResidualSplitElement s m c).val.val * (E₀ v.val).val) := by
      change Matrix.trace ((quaternionicOrdinaryCanonicalLieEquiv s m (E₀ (H c))).val *
        (quaternionicOrdinaryCanonicalLieEquiv s m (E₀ v.val)).val) = _
      rw [hs]
      exact quaternionicOrdinaryCanonicalLieEquiv_trace_pair s m
        (quaternionicResidualSplitElement s m c).val (E₀ v.val)
    change (1 / 2 : ℂ) * Matrix.trace
      (Matrix.diagonal (fun i ↦ (w c i : ℂ)) * (Φ v.val).val) = _
    rw [← hSplitMatrix, quaternionicSplitTraceDirection_apply]
    exact congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) hTrace
  have hCoarseDifferentialCompact (D : AlgebraicGroupLieAlgebra ℂ
      (quaternionicResidualOrdinaryCompactCoordinates s m c)) :
      coarseDifferential (Kc.inclusion D) = 0 := by
    rw [hCoarseDifferential]
    exact quaternionicSplitTraceDirection_compact_zero s m c
      (coordinateTangentMap (quaternionicLieCentralizerRestriction (s + m) s (H c)).hom D)
  let axisEq : DecidableEq A₀ := inferInstance
  let axisOrder := LinearOrder.lift' (Fintype.equivFin A₀) (Fintype.equivFin A₀).injective
  letI : LinearOrder A₀ :=
    { axisOrder with
      toDecidableEq := axisEq
      compare_eq_compareOfLessAndEq := by
        rw [show axisEq = axisOrder.toDecidableEq from Subsingleton.elim _ _]
        exact axisOrder.compare_eq_compareOfLessAndEq }
  let i₀ : A₀ := .inr (.inl ⟨0, by change 0 < n + 1; omega⟩)
  letI : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling
    (signaturePlaneSign (Fin (s + m)) (Fin s)) (signaturePlaneSign_square _ _)
  letI : IsKilling ℂ g := isKilling_complexification
  letI : IsKilling ℂ (LieAlgebra.Symplectic.sp A₀ ℂ) := Φ.isKilling
  let κ₀ := killingForm ℂ (LieAlgebra.Symplectic.sp A₀ ℂ)
    (SectionFour.symplecticAxisCoroot i₀) (SectionFour.symplecticAxisCoroot i₀)
  have hκ₀ : κ₀ ≠ 0 := SectionFour.killingForm_symplecticAxisCoroot_ne_zero i₀
  have hSignedDiagonal : Matrix.diagonal
      (Sum.elim (fun i : A₀ ↦ (weights c i : ℂ)) (fun i ↦ -(weights c i : ℂ))) =
        Matrix.diagonal (fun i ↦ (w c i : ℂ)) := by
    congr 1
    funext i
    cases i <;> simp [weights, w, quaternionicOrdinaryCanonicalSplitEigenvalues,
      OrdinaryInduction.splitDiagonalWeights, Complex.ofReal_neg]
  have hCoarsePositiveTrace (v : Lc) : coarseDifferential v =
      ∑ i : A₀, (Φ v.val).val (.inl i) (.inl i) * (weights c i : ℂ) := by
    change (1 / 2 : ℂ) * Matrix.trace
      (Matrix.diagonal (fun i ↦ (w c i : ℂ)) * (Φ v.val).val) = _
    rw [← hSignedDiagonal]
    exact (symplectic_positive_diagonal_sum_eq_half_trace
      (fun i : A₀ ↦ (weights c i : ℂ)) (Φ v.val)).symm.trans
        (Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _))
  have hSplitDiagonal : Φ (H c) = SectionFour.symplecticLevi
      (Matrix.diagonal (fun i : A₀ ↦ (weights c i : ℂ))) := by
    apply Subtype.ext
    rw [hSplitMatrix, SectionFour.symplecticLevi_diagonal_matrix]
    exact hSignedDiagonal.symm
  have hKillingDifferential (v : Lc) :
      killingForm ℂ g v.val (H c) = κ₀ * coarseDifferential v := by
    rw [← killingForm_of_equiv_apply Φ, hSplitDiagonal,
      killingForm_symplecticDiagonal_finite _ _ i₀, hCoarsePositiveTrace]
  have hDifferentialLinear : coarseDifferential.toLinearMap =
      κ₀⁻¹ • (((killingForm ℂ g).flip (H c)).comp Lc.incl.toLinearMap) := by
    apply LinearMap.ext
    intro v
    change coarseDifferential v = κ₀⁻¹ * killingForm ℂ g v.val (H c)
    rw [hKillingDifferential, ← mul_assoc, inv_mul_cancel₀ hκ₀, one_mul]
  have hRestrictInvariant {B V W : Type} [CommRing B] [Algebra ℂ B]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (a : ℂ) (p : V →ₗ[ℂ] W) (k : W →ₗ[ℂ] ℂ) (χ : V →ₗ[ℂ] ℂ)
      (hχ : χ = a • k.comp p) (v : V) (x : V ⊗[ℂ] B) (y : W ⊗[ℂ] B)
      (hp : p.rTensor B x = y) (hk : k.rTensor B y = k (p v) ⊗ₜ[ℂ] (1 : B)) :
      χ.rTensor B x = χ v ⊗ₜ[ℂ] (1 : B) := by
    rw [hχ, LinearMap.rTensor_smul, LinearMap.smul_apply, LinearMap.rTensor_comp_apply,
      hp, hk]
    rfl
  have hCoarseDifferentialRational (v : Lc) :
      coarseDifferential.toLinearMap.rTensor
          (quaternionicResidualOrdinaryCompactCoordinates s m c) (Kc.adjoint.coact v) =
        coarseDifferential v ⊗ₜ[ℂ]
          (1 : quaternionicResidualOrdinaryCompactCoordinates s m c) := by
    let Bc := quaternionicResidualOrdinaryCompactCoordinates s m c
    have hKilling := killingForm_fixed_rational (B := Bc) (g := g) coarseAmbient.adjoint
      (quaternionicResidualOrdinaryAmbient_preservesBracket s m c) (H c)
        (quaternionicLieCentralizerAmbientPair_fixes (s + m) s (H c)) v.val
    have hAdjoint := LinearMap.congr_fun
      (quaternionicResidualOrdinaryLeviPair_adjoint s m c) v
    exact hRestrictInvariant (B := Bc) κ₀⁻¹ Lc.incl.toLinearMap
      ((killingForm ℂ g).flip (H c)) coarseDifferential.toLinearMap hDifferentialLinear
      v (Kc.adjoint.coact v) (coarseAmbient.adjoint.coact v.val) hAdjoint hKilling
  have hTangentOne {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (D : AlgebraicGroupLieAlgebra ℂ B) : tangentFunctional B D (1 : B) = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  let coarseLeviCharacter : PairCharacter
      (B := quaternionicResidualOrdinaryCompactCoordinates s m c) (g := Lc) Kc :=
    { value := 1
      differential := coarseDifferential
      adjoint := hCoarseDifferentialRational
      tangent := fun D ↦ (hCoarseDifferentialCompact D).trans (hTangentOne D).symm }
  let coarseCharacter : PairCharacter outerData.parabolicData.parabolicPair :=
    coarseLeviCharacter.pullbackAlong outerData.parabolicData.projection
      outerData.parabolicData.projection_inclusion outerData.parabolicData.projection_adjoint
  have hCoarseCharacterValue : coarseCharacter.value = 1 := rfl
  have hFineZeroParameter : quaternionicResidualOrdinaryStandardParameters s m 0 c =
      quaternionicResidualOrdinaryParameters s m c := by
    simp only [quaternionicResidualOrdinaryStandardParameters, Pi.zero_apply,
      Nat.cast_zero, zero_div, sub_zero, quaternionicResidualOrdinaryParameters,
      quaternionicResidualOrdinaryParabolicLineParameter]
    rfl
  have hPairedSum (d : Fin m ⊕ (Fin s ⊕ Fin s) → ℂ) :
      (∑ i : Fin m ⊕ (Fin s ⊕ Fin s), d i * (weights c i : ℂ)) =
        ∑ i : Fin s, (c i : ℂ) * (d (.inr (.inl i)) + d (.inr (.inr i))) := by
    simp only [weights, quaternionicOrdinaryCanonicalSplitWeights, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (add_mul _ _ _).symm.trans (mul_comm _ _)
  have hProjectedDiagonal (b : Fin s → ℝ)
      (v : quaternionicResidualOrdinaryParabolic s m b) (i : A₀) :
      (Φ (quaternionicResidualOrdinaryLeviProjection s m b v).val).val (.inl i) (.inl i) =
        (Φ v.val).val (.inl i) (.inl i) :=
    (hProjectionEntry b v (.inl i) (.inl i)).trans (if_pos rfl)
  have hCoarseCharacterFine (v : Df) :
      coarseCharacter.differential (fineInclusion v) =
        (quaternionicResidualOrdinaryStandardParameters s m 0 c).differential v := by
    let p := quaternionicResidualOrdinaryLeviProjection s m c (fineInclusion v)
    let d (i : A₀) := (Φ p.val).val (.inl i) (.inl i)
    have he (i : A₀) : d i =
        (Φ (quaternionicResidualOrdinaryLeviProjection s m d₀ v).val).val (.inl i) (.inl i) :=
      (hProjectedDiagonal c (fineInclusion v) i).trans
        ((congrArg (fun y : g ↦ (Φ y).val (.inl i) (.inl i)) (hval v)).trans
          (hProjectedDiagonal d₀ v i).symm)
    have hzero := congrArg (fun χ : PairCharacter
        (quaternionicResidualOrdinaryNormalizedData s m d₀).parabolicData.parabolicPair ↦
          χ.differential v) hFineZeroParameter
    refine Eq.trans ?_ hzero.symm
    refine (hCoarsePositiveTrace p).trans ((hPairedSum d).trans (Eq.trans ?_
      (quaternionicResidualOrdinaryParameters_differential s m c v).symm))
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun z : ℂ ↦ (c i : ℂ) * z) ?_
    exact (congrArg₂ (fun x y : ℂ ↦ x + y) (he (.inr (.inl i))) (he (.inr (.inr i)))).trans
      (quaternionicResidualRegularFibreTrace_canonical s m i
        (quaternionicResidualOrdinaryLeviProjection s m d₀ v)).symm
  exact ⟨coarseCharacter, hCoarseCharacterValue, hCoarseCharacterFine⟩

end ClassicalFPP.SectionFive
