import ClassicalFPP.SectionFourStagedEvaluation
import ClassicalFPP.SectionFiveQuaternionicInnerInduction
import ClassicalFPP.SectionFiveQuaternionicRelativeStage
import ClassicalFPP.SectionFiveQuaternionicCoarseCharacter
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


set_option maxHeartbeats 45000000 in
/-- For a nonnegative monotone parameter the normalized ordinary induction
in the specified chamber admits induction in stages, compatibly with evaluation
at the identity. The linear and parabolic identities are stated explicitly. -/
theorem quaternionicChamber_positive_induction_in_stages {Λ : Type} (n m : ℕ)
    (lam : Weight (n + 1)) (x : Λ → Fin (n + 1) → ℝ) (p₀ : Λ)
    (positiveChamber : QuaternionicOrdinaryChamber (n + 1))
    (hpos : (∀ i, 0 ≤ quaternionicChamberExponents positiveChamber (x p₀) i) ∧
      Monotone (quaternionicChamberExponents positiveChamber (x p₀))) :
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
    (∀ (d : Fin s → ℝ) (v : g),
        v ∈ quaternionicResidualOrdinaryParabolic s m d ↔
          Φ v ∈ SectionFour.lemma47SplitParabolicMatrixLie (weights d)) →
    (∀ (d e : Fin s → ℝ)
        (hblock : ∀ i j : A₀ ⊕ A₀, w d i = w d j → w e i = w e j),
        quaternionicResidualOrdinaryLevi s m d ≤ quaternionicResidualOrdinaryLevi s m e) →
    (∀ (d : Fin s → ℝ)
        (v : quaternionicResidualOrdinaryParabolic s m d) (i j : A₀ ⊕ A₀),
        (Φ (quaternionicResidualOrdinaryLeviProjection s m d v).val).val i j =
          if w d i = w d j then (Φ v.val).val i j else 0) →
    (∀ (d e : Fin s → ℝ)
        (hblock : ∀ i j : A₀ ⊕ A₀, w d i = w d j → w e i = w e j),
        quaternionicLieCentralizerHopfIdeal (s + m) s (H e) ≤
          quaternionicLieCentralizerHopfIdeal (s + m) s (H d)) →
    (∀ {B C D V : Type} [CommRing B] [HopfAlgebra ℂ B]
        [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
        [AddCommGroup V] [Module ℂ V] (φ : B →ₐc[ℂ] C) (ψ : C →ₐc[ℂ] D)
        (χ : B →ₐc[ℂ] D) (he : ψ.comp φ = χ) (c : TauCeti.Comodule ℂ B V),
        corestrictRationalComodule ψ.toCoalgHom (corestrictRationalComodule φ.toCoalgHom c) =
          corestrictRationalComodule χ.toCoalgHom c) →
    (∀ {B C D : Type} [CommRing B] [HopfAlgebra ℂ B]
        [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
        (φ : B →ₐc[ℂ] C) (ψ : C →ₐc[ℂ] D) (χ : B →ₐc[ℂ] D)
        (he : ψ.comp φ = χ) (z : AlgebraicGroupLieAlgebra ℂ D),
        coordinateTangentMap φ (coordinateTangentMap ψ z) = coordinateTangentMap χ z) →
    (∀ {B C V W : Type} [CommRing B] [HopfAlgebra ℂ B]
        [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
        [AddCommGroup W] [Module ℂ W] (φ : B →ₐc[ℂ] C)
        (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
        (j : V →ₗ[ℂ] W) (hj : (j.rTensor B).comp c.coact = d.coact.comp j),
        (j.rTensor C).comp (corestrictRationalComodule φ.toCoalgHom c).coact =
          (corestrictRationalComodule φ.toCoalgHom d).coact.comp j) →
    let a := positiveChamber
    let X := quaternionicChamberStandardFamily s m lam x p₀ a
    let degrees := quaternionicChamberDegrees a lam
    let c := quaternionicChamberExponents a (x p₀)
    ∃ stage : QuaternionicOrdinaryCoarseStage s m c,
      ∃ χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair,
        χ.value = 1 ∧
        (∀ v : quaternionicResidualOrdinaryParabolic s m (quaternionicResidualRegularParameters s),
          χ.differential (stage.fineInclusion v) =
            (quaternionicResidualOrdinaryStandardParameters s m 0 c).differential v) ∧
        let Z₀ := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
        let U₀ := quaternionicCoarseZeroInduction s m c stage degrees
        let O := (quaternionicResidualOrdinaryNormalizedData s m c).parameterFunctor χ
          (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket
        ∃ e : X ≅ O.obj U₀,
          (quaternionicChamberFibreCoordinates s m lam a).toLinearMap.comp
              ((stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter Z₀).comp
                (((quaternionicResidualOrdinaryNormalizedData s m c).parameterEvaluation
                  (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ U₀).comp
                    (GKModule.linearMap e.hom))) =
            quaternionicChamberEvaluation s m lam (x p₀) a ∧
            stage.inner.parabolicData.parabolic.toSubmodule ⊔
              (quaternionicResidualOrdinaryLeviPair s m c).inclusion.range.toSubmodule = ⊤ := by
  classical
  intro s g₀ g A₀ weights w Φ H
  intro hSplitMatrix hParabolicCoordinates hLeviTransfer hProjectionEntry hCentralizerIdealLe
  intro hCorestrictComp hTangentComp hRestrictAdjoint
  intro a X degrees c
  let d₀ := quaternionicResidualRegularParameters s
  let Lc := quaternionicResidualOrdinaryLevi s m c
  let Kc := quaternionicResidualOrdinaryLeviPair s m c
  let Df := quaternionicResidualOrdinaryParabolic s m d₀
  let fineData := quaternionicResidualOrdinaryNormalizedData s m d₀
  let outerData := quaternionicResidualOrdinaryNormalizedData s m c
  let originalPair := originalQuaternionicSymplecticCartanPair (s + m) s
  let coarseAmbient := quaternionicLieCentralizerAmbientPair (s + m) s (H c)
  let outerSection : Lc →ₗ⁅ℂ⁆ quaternionicResidualOrdinaryParabolic s m c :=
    LieSubalgebra.inclusion (adjointCentralizer_le_nonnegative (H c))
  have hOuterSection : outerData.parabolicData.projection.comp outerSection = LieHom.id := by
    apply LieHom.ext
    intro v
    exact quaternionicResidualOrdinaryLeviProjection_left s m c v
  refine (quaternionicOrdinary_exists_relative_stage s m c hpos
    hParabolicCoordinates hProjectionEntry
    (fun inc same ↦ quaternionicOrdinary_exists_inner_induction s m c inc
      (hCentralizerIdealLe d₀ c same) (@hCorestrictComp) (@hTangentComp) (@hRestrictAdjoint))).elim
    fun stage hstage ↦ ?_
  refine hstage.elim fun toRelative hrest ↦ ?_
  refine hrest.elim fun toFine hmaps ↦ ?_
  have hb := hmaps.1
  have hc := hmaps.2.1
  have hproj := hmaps.2.2.1
  have hCoarseKernelContained := hmaps.2.2.2.1
  have hHalfDensityAdd := hmaps.2.2.2.2.1
  have hRelativeSpan := hmaps.2.2.2.2.2
  let inner := stage.inner
  let fineInclusion := stage.fineInclusion
  let zeroCharacter := stage.zeroCharacter
  refine (quaternionicOrdinary_exists_coarse_character n m c hSplitMatrix hProjectionEntry
    fineInclusion stage.fineInclusion_val).elim fun coarseCharacter hχ ↦ ?_
  have hCoarseCharacterValue := hχ.1
  have hCoarseCharacterFine := hχ.2
  have hTangentOne {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (D : AlgebraicGroupLieAlgebra ℂ B) : tangentFunctional B D (1 : B) = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  have hCharacterEigenvector {L : Type} [LieRing L] [LieAlgebra ℂ L]
      (ξ : L →ₗ⁅ℂ⁆ ℂ) (x z : L) (r : ℂ) (hr : r ≠ 0) (he : ⁅x, z⁆ = r • z) :
      ξ z = 0 := by
    have hzero : ⁅ξ x, ξ z⁆ = (0 : ℂ) := by
      simp only [Ring.lie_def, mul_comm, sub_self]
    have h : r * ξ z = 0 := (ξ.toLinearMap.map_smul r z).symm.trans
      ((congrArg ξ he.symm).trans ((ξ.map_lie x z).trans hzero))
    exact (mul_eq_zero.mp h).resolve_left hr
  have hCoarseKernelCharacter
      (ξ : quaternionicResidualOrdinaryParabolic s m c →ₗ⁅ℂ⁆ ℂ)
      (v : quaternionicResidualOrdinaryParabolic s m c)
      (hv : outerData.parabolicData.projection v = 0) : ξ v = 0 := by
    let Q := quaternionicResidualOrdinaryParabolic s m c
    have hKernel : (quaternionicResidualOrdinaryRadical s m c).toSubmodule ≤
        ξ.toLinearMap.ker.map Q.incl.toLinearMap := by
      rw [quaternionicResidualOrdinaryRadical_eigenspaces]
      refine iSup_le fun r ↦ iSup_le fun hr z hz ↦ ?_
      let zq : Q := ⟨z, Submodule.mem_iSup_of_mem ⟨r, le_of_lt hr⟩ hz⟩
      let Hq : Q := ⟨H c, adjointCentralizer_le_nonnegative (H c) (lie_self (H c))⟩
      have hLie : ⁅Hq, zq⁆ = (r : ℂ) • zq :=
        Subtype.ext (Module.End.mem_eigenspace_iff.mp hz)
      exact ⟨zq, hCharacterEigenvector ξ Hq zq (r : ℂ)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) hLie, rfl⟩
    obtain ⟨z, hz, he⟩ := hKernel
      ((quaternionicResidualOrdinaryLeviProjection_kernel s m c v).mp hv)
    exact (congrArg ξ (show z = v from Subtype.ext he)).symm.trans hz
  let Z₀ := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
  let fineContinuous := quaternionicResidualOrdinaryStandardParameters s m 0 c
  let U₀ := quaternionicCoarseZeroInduction s m c stage degrees
  have hStagesZero : outerData.StagedEvaluation inner originalPair.preservesBracket
      stage.coarse_bracket coarseCharacter zeroCharacter Z₀ fineData fineContinuous := by
    let Bc := quaternionicResidualOrdinaryCompactCoordinates s m c
    let Q := quaternionicResidualOrdinaryParabolic s m c
    letI : Module.Flat ℂ Bc :=
      @Module.Flat.of_free ℂ Bc _ _ _ (Module.Free.of_divisionRing ℂ Bc)
    have hTangent : outerSection.comp Kc.inclusion = outerData.parabolicData.parabolicPair.inclusion := rfl
    have hSectionAdjoint : (outerSection.toLinearMap.rTensor Bc).comp Kc.adjoint.coact =
        outerData.parabolicData.parabolicPair.adjoint.coact.comp outerSection.toLinearMap := by
      exact rTensor_colinear_of_injective_factor Q.incl.toLinearMap Subtype.val_injective
        outerSection.toLinearMap Lc.incl.toLinearMap Kc.adjoint.coact
        outerData.parabolicData.parabolicPair.adjoint.coact coarseAmbient.adjoint.coact rfl
        (quaternionicResidualOrdinaryParabolicPair_adjoint s m c)
        (quaternionicResidualOrdinaryLeviPair_adjoint s m c)
    let χs : Bool → PairCharacter outerData.parabolicData.parabolicPair :=
      fun which ↦ if which then outerData.halfDensity else coarseCharacter
    let ζ := PairCharacter.finiteTrivialSum χs (fun which ↦ by
      cases which
      · exact congrArg GroupLike.val hCoarseCharacterValue
      · rfl)
    have hζ (v : Q) : ζ.differential v =
        outerData.halfDensity.differential v + coarseCharacter.differential v := by
      exact LinearMap.congr_fun (Fintype.sum_bool
        (fun which ↦ (χs which).differential.toLinearMap)) v
    let ψ := (OrdinaryInduction.trivialCompactScale _ ζ
      (fun D ↦ (ζ.tangent D).trans (hTangentOne D)) (-1)).pullbackAlong
        outerSection hTangent hSectionAdjoint
    have hSum (x y a b d e : ℂ) (hx : x = a + b) (hy : d = y) (he : e = 0) :
        x + y = (a + d) + (b + e) := by
      rw [hx, hy, he, add_zero, add_right_comm]
    refine outerData.stagedEvaluation_of_nested_parabolics inner originalPair.preservesBracket
      stage.coarse_bracket coarseCharacter zeroCharacter Z₀ fineData fineContinuous
      outerSection hOuterSection
      (quaternionicResidualOrdinaryLeviPair_inclusion s m c)
      (quaternionicResidualOrdinaryLeviPair_adjoint s m c)
      fineInclusion toRelative toFine ?_ hb hc hproj hCoarseKernelContained ?_ ?_ ?_
      ψ rfl ?_ (quaternionicResidualOrdinaryStandardParameters_value s m 0 c)
      (congrArg GroupLike.val stage.zeroCharacter_value)
      (congrArg GroupLike.val hCoarseCharacterValue) ?_ hRelativeSpan
    · exact LieHom.ext fun v ↦ stage.fineInclusion_val v
    · exact LinearMap.ext fun z ↦ stage.compact_square z
    · exact fun v ↦ hSum (fineData.halfDensity.differential v)
        (fineContinuous.differential v)
        (outerData.halfDensity.differential (fineInclusion v))
        (inner.halfDensity.differential (toRelative v))
        (coarseCharacter.differential (fineInclusion v))
        (zeroCharacter.differential (toRelative v))
        (hHalfDensityAdd v) (hCoarseCharacterFine v) (stage.zeroCharacter_differential _)
    · intro v hv
      exact (congrArg₂ (fun x y : ℂ ↦ x + y)
        (hCoarseKernelCharacter outerData.halfDensity.differential v hv)
        (hCoarseKernelCharacter coarseCharacter.differential v hv)).trans (add_zero 0)
    · intro v
      change (-1 : ℂ) * ζ.differential (outerSection v) =
        -(outerData.halfDensity.differential (outerSection v) +
          coarseCharacter.differential (outerSection v))
      exact (neg_one_mul _).trans (congrArg Neg.neg (hζ (outerSection v)))
    · rw [originalPair.range_eq_fixed]
      exact quaternionicResidualOrdinaryParabolic_compact_sum s m c
  let fineNormalized := (fineData.parameterFunctor fineContinuous originalPair.preservesBracket).obj Z₀
  let rawCoefficient := quaternionicResidualOrdinarySymmetricCoefficient s m degrees
  let originalParameter := quaternionicResidualOrdinaryStandardParameters s m degrees c
  let originalEvaluation := fineData.parameterEvaluation originalPair.preservesBracket
    originalParameter rawCoefficient
  let fineEvaluation := fineData.parameterEvaluation originalPair.preservesBracket fineContinuous Z₀
  have hCoefficientComparison : ∃ e : X ≅ fineNormalized,
      fineEvaluation.comp (GKModule.linearMap e.hom) = originalEvaluation := by
    have hLeviAdd (v : quaternionicResidualOrdinaryLevi s m d₀) :
        (quaternionicResidualOrdinaryLeviParameters s m degrees c).differential v =
          (quaternionicResidualOrdinaryLeviParameters s m degrees 0).differential v +
            (quaternionicResidualOrdinaryLeviParameters s m 0 c).differential v := by
      simp only [quaternionicResidualOrdinaryLeviParameters_differential,
        Pi.zero_apply, Complex.ofReal_zero, Nat.cast_zero, zero_div, sub_zero]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    have hFineAdd (v : Df) : originalParameter.differential v =
        (quaternionicResidualOrdinaryLeviParameters s m degrees 0).differential
          (fineData.parabolicData.projection v) + fineContinuous.differential v := by
      let ev (χ : PairCharacter fineData.parabolicData.parabolicPair) := χ.differential v
      have h₁ := congrArg ev
        (quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m degrees c)
      have h₀ := congrArg ev
        (quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m 0 c)
      exact h₁.trans ((hLeviAdd (fineData.parabolicData.projection v)).trans
        (congrArg (fun z : ℂ ↦ (quaternionicResidualOrdinaryLeviParameters s m degrees 0).differential (fineData.parabolicData.projection v) + z) h₀.symm))
    exact parameterIso_of_coefficientShift fineData originalPair.preservesBracket
      originalParameter fineContinuous (quaternionicResidualOrdinaryLeviParameters s m degrees 0)
      rawCoefficient rfl rfl rfl hFineAdd
  refine hCoefficientComparison.elim fun coefficientComparison hCoefficientEvaluation ↦ ?_
  refine Exists.elim hStagesZero fun stagesZero hStagesEvaluation ↦ ?_
  let stages := coefficientComparison ≪≫ stagesZero
  have hStagesOriginal : (quaternionicChamberFibreCoordinates s m lam a).toLinearMap.comp
      ((inner.parameterEvaluation stage.coarse_bracket zeroCharacter Z₀).comp
        ((outerData.parameterEvaluation originalPair.preservesBracket coarseCharacter U₀).comp
          (GKModule.linearMap stages.hom))) =
            quaternionicChamberEvaluation s m lam (x p₀) a := by
    apply LinearMap.ext
    intro z
    change quaternionicChamberFibreCoordinates s m lam a
      (inner.parameterEvaluation stage.coarse_bracket zeroCharacter Z₀
        (outerData.parameterEvaluation originalPair.preservesBracket coarseCharacter U₀
          (GKModule.linearMap stagesZero.hom
            (GKModule.linearMap coefficientComparison.hom z)))) =
      quaternionicChamberFibreCoordinates s m lam a (originalEvaluation z)
    have hStages := LinearMap.congr_fun hStagesEvaluation
      (GKModule.linearMap coefficientComparison.hom z)
    have hCoefficient := LinearMap.congr_fun hCoefficientEvaluation z
    exact congrArg (quaternionicChamberFibreCoordinates s m lam a) (hStages.trans hCoefficient)
  exact ⟨stage, coarseCharacter, hCoarseCharacterValue,
    hCoarseCharacterFine, stages, hStagesOriginal, hRelativeSpan⟩

end ClassicalFPP.SectionFive
