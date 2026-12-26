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


set_option maxHeartbeats 1500000 in
/-- A relative parabolic with the prescribed inclusion, projection and
compact restriction determines the inner normalized induction. -/
private theorem stage_of_relative_parabolic
    {A B C g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    {P : PairCoordinates A g} {coarse fine : LieSubalgebra ℂ g}
    {Kc : PairCoordinates B coarse} {Kf : PairCoordinates C fine}
    (Nc : OrdinaryInduction.NormalizedData P Kc)
    (Nf : OrdinaryInduction.NormalizedData P Kf)
    (R : SectionFour.RelativeNormalizedInductionData
      (A := B) (B := C) (g := coarse) (l := fine) Kc Kf)
    (ht : ∀ D : AlgebraicGroupLieAlgebra ℂ C,
      LinearMap.trace ℂ R.radical.V (R.radical.action (R.parabolicPair.inclusion D)) = 0)
    (hb : EnvelopingCoaction.PreservesBracket Kc.adjoint)
    (inc : Nf.parabolicData.parabolic ≤ Nc.parabolicData.parabolic)
    (he : R.parabolic = Nf.parabolicData.parabolic.comap coarse.incl)
    (j : R.parabolic →ₗ⁅ℂ⁆ Nf.parabolicData.parabolic)
    (hj : ∀ X, (j X).val = X.val.val)
    (hp : R.projection = Nf.parabolicData.projection.comp j)
    (hc : ∀ z : A, R.compact.coordinate (Nc.parabolicData.compact.coordinate z) =
      Nf.parabolicData.compact.coordinate z) :
    ∃ stage : OrdinaryKnappSteinCoarseStage P coarse fine Kc Kf Nc Nf,
      stage.fineInclusion = LieSubalgebra.inclusion inc := by
  let inner := OrdinaryInduction.normalizedDataOfTraceZero
    (A := B) (B := C) (g := coarse) (l := fine) (P := Kc) (L := Kf) R ht
  let trivialCharacter {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
      [LieRing L] [LieAlgebra ℂ L] (P : PairCoordinates B L) : PairCharacter P :=
    { value := 1
      differential := 0
      adjoint := by
        intro v
        change (0 : L →ₗ[ℂ] ℂ).rTensor B (P.adjoint.coact v) =
          (0 : ℂ) ⊗ₜ[ℂ] (1 : B)
        rw [LinearMap.rTensor_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
      tangent := by
        intro D
        change 0 = Coalgebra.counit (R := ℂ) (D.val 1)
        rw [D.val.map_one_eq_zero, map_zero] }
  let χ := @trivialCharacter C R.parabolic _ _
    (LieSubalgebra.lieRing ℂ coarse R.parabolic) (LieSubalgebra.lieAlgebra ℂ coarse R.parabolic)
    R.parabolicPair
  let stage : OrdinaryKnappSteinCoarseStage P coarse fine Kc Kf Nc Nf :=
    { inner := inner
      coarse_bracket := hb
      fineInclusion := LieSubalgebra.inclusion inc
      fineInclusion_val := fun _ ↦ rfl
      inner_parabolic := he
      inner_projection := fun X ↦ by
        refine congrArg (fun y : fine ↦ y.val) ((DFunLike.congr_fun hp X).trans ?_)
        exact congrArg Nf.parabolicData.projection (Subtype.ext (hj X))
      compact_square := hc
      zeroCharacter := χ
      zeroCharacter_value := rfl
      zeroCharacter_differential := fun _ ↦ rfl }
  exact ⟨stage, rfl⟩

set_option maxHeartbeats 18000000 in
/-- Nested parabolics and the corresponding inclusion of compact
centralizer ideals yield the normalized ordinary induction in the
coarse Levi with the prescribed fine inclusion. -/
theorem quaternionicOrdinary_exists_inner_induction (s m : ℕ) (c : Fin s → ℝ)
    (hFineLeCoarse : quaternionicResidualOrdinaryParabolic s m
      (quaternionicResidualRegularParameters s) ≤ quaternionicResidualOrdinaryParabolic s m c) :
    let g₀ := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
    let g := ℂ ⊗[ℝ] g₀
    let H (d : Fin s → ℝ) : g :=
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
    let d₀ := quaternionicResidualRegularParameters s
    quaternionicLieCentralizerHopfIdeal (s + m) s (H c) ≤
      quaternionicLieCentralizerHopfIdeal (s + m) s (H d₀) →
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
    ∃ stage : QuaternionicOrdinaryCoarseStage s m c,
      stage.fineInclusion = LieSubalgebra.inclusion hFineLeCoarse := by
  classical
  intro g₀ g H d₀ hIdeal
  intro hCorestrictComp hTangentComp hRestrictAdjoint
  have hComposeColinear {B V W Z : Type} [AddCommGroup B] [Module ℂ B]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup Z] [Module ℂ Z] (f : V →ₗ[ℂ] W) (j : W →ₗ[ℂ] Z)
      {dV : V →ₗ[ℂ] V ⊗[ℂ] B} {dW : W →ₗ[ℂ] W ⊗[ℂ] B} {dZ : Z →ₗ[ℂ] Z ⊗[ℂ] B}
      (hf : (f.rTensor B).comp dV = dW.comp f)
      (hj : (j.rTensor B).comp dW = dZ.comp j) :
      ((j.comp f).rTensor B).comp dV = dZ.comp (j.comp f) := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
      hj, LinearMap.comp_assoc]
  let ambientCoordinates := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
  let Ifine := quaternionicLieCentralizerHopfIdeal (s + m) s (H d₀)
  let Icoarse := quaternionicLieCentralizerHopfIdeal (s + m) s (H c)
  let rfine := (quaternionicLieCentralizerRestriction (s + m) s (H d₀)).hom
  let Bfine := quaternionicResidualOrdinaryCompactCoordinates s m d₀
  letI : CommRing Bfine := inferInstance
  letI : Algebra ℂ Bfine := inferInstance
  letI : Module ℂ Bfine := Algebra.toModule
  letI : HopfAlgebra ℂ Bfine := inferInstance
  have hFinePoints : AlgebraicPointsSeparate Bfine :=
    quaternionicResidualOrdinaryCompactAlgebraicPointsSeparate s m
  have hIdealLe : Icoarse ≤ Ifine :=
    hIdeal
  let compactRestriction :=
    (CommHopfAlgCat.quotientMapOfLe (CommHopfAlgCat.of ℂ ambientCoordinates) hIdealLe).hom
  have hCompactSquare : compactRestriction.comp
      (quaternionicLieCentralizerRestriction (s + m) s (H c)).hom = rfine := by
    ext z
    exact congrArg (fun f : CommHopfAlgCat.of ℂ ambientCoordinates ⟶
        quaternionicLieCentralizerCoordinateAlgebra (s + m) s (H d₀) ↦ f.hom z)
      (CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe
        (CommHopfAlgCat.of ℂ ambientCoordinates) hIdealLe)
  let Lc := quaternionicResidualOrdinaryLevi s m c
  let Kc := quaternionicResidualOrdinaryLeviPair s m c
  let Kf := quaternionicResidualOrdinaryLeviPair s m d₀
  let Df := quaternionicResidualOrdinaryParabolic s m d₀
  let Pf := quaternionicResidualOrdinaryParabolicPair s m d₀
  let Af := quaternionicLieCentralizerAmbientPair (s + m) s (H d₀)
  let Qc := SectionFour.coordinateRestrictedPair Kc compactRestriction
  let Srel := Df.comap Lc.incl
  let toFine : Srel →ₗ⁅ℂ⁆ Df :=
    { toFun v := ⟨v.val.val, v.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }
  letI : Module.Flat ℂ Bfine :=
    @Module.Flat.of_free ℂ Bfine _ _ _ (Module.Free.of_divisionRing ℂ Bfine)
  have hLcAdjoint : (Lc.incl.toLinearMap.rTensor Bfine).comp Qc.adjoint.coact =
      Af.adjoint.coact.comp Lc.incl.toLinearMap := by
    have hj := hRestrictAdjoint compactRestriction Kc.adjoint
      (quaternionicLieCentralizerAmbientPair (s + m) s (H c)).adjoint Lc.incl.toLinearMap
      (quaternionicResidualOrdinaryLeviPair_adjoint s m c)
    have he := hCorestrictComp _ compactRestriction rfine hCompactSquare
      (originalQuaternionicSymplecticCartanPair (s + m) s).adjoint
    exact hj.trans (congrArg (fun c : TauCeti.Comodule ℂ Bfine g ↦
      c.coact.comp Lc.incl.toLinearMap) he)
  have hLcTangent (D : AlgebraicGroupLieAlgebra ℂ Bfine) :
      (Qc.inclusion D).val = Af.inclusion D :=
    congrArg (originalQuaternionicSymplecticCartanPair (s + m) s).inclusion
      (hTangentComp _ compactRestriction rfine hCompactSquare D)
  have hStable (point : Bfine →ₐ[ℂ] ℂ) (v : Lc) (hv : v ∈ Srel) :
      atPoint point Qc.adjoint v ∈ Srel := by
    let vf : Df := ⟨v.val, hv⟩
    have hc := atPoint_natural point (c := Qc.adjoint) (d := Af.adjoint)
      Lc.incl.toLinearMap hLcAdjoint v
    have hf := atPoint_natural point (c := Pf.adjoint) (d := Af.adjoint)
      Df.incl.toLinearMap (quaternionicResidualOrdinaryParabolicPair_adjoint s m d₀) vf
    exact (congrArg (fun z : g ↦ z ∈ Df) (hc.symm.trans hf)).mpr
      (atPoint point Pf.adjoint vf).property
  let relativePair : PairCoordinates Bfine Srel :=
    { inclusion :=
        { toLinearMap := Qc.inclusion.toLinearMap.codRestrict Srel.toSubmodule (fun D ↦ by
            change (Qc.inclusion D).val ∈ Df
            rw [hLcTangent]
            exact (Pf.inclusion D).property)
          map_lie' := fun {D E} ↦ Subtype.ext (Qc.inclusion.map_lie D E) }
      adjoint :=
        letI := Qc.adjoint
        (subcomoduleOfAlgebraicPoints hFinePoints Qc.adjoint Srel.toSubmodule hStable).instComodule }
  have hRelativeAdjoint : (Srel.incl.toLinearMap.rTensor Bfine).comp
      relativePair.adjoint.coact = Qc.adjoint.coact.comp Srel.incl.toLinearMap :=
    letI := Qc.adjoint
    (subcomoduleOfAlgebraicPoints hFinePoints Qc.adjoint Srel.toSubmodule hStable).subtype.map_coact
  have hToFineAdjoint : (toFine.toLinearMap.rTensor Bfine).comp
      relativePair.adjoint.coact = Pf.adjoint.coact.comp toFine.toLinearMap := by
    exact rTensor_colinear_of_injective_factor Df.incl.toLinearMap Subtype.val_injective
      toFine.toLinearMap (Lc.incl.toLinearMap.comp Srel.incl.toLinearMap)
      relativePair.adjoint.coact Pf.adjoint.coact Af.adjoint.coact rfl
      (quaternionicResidualOrdinaryParabolicPair_adjoint s m d₀)
      (hComposeColinear Srel.incl.toLinearMap Lc.incl.toLinearMap hRelativeAdjoint hLcAdjoint)
  have hToFineTangent : toFine.comp relativePair.inclusion = Pf.inclusion := by
    apply LieHom.ext
    intro D
    exact Subtype.ext (hLcTangent D)
  have hAmbientDifferential (D : AlgebraicGroupLieAlgebra ℂ Bfine) (v : g) :
      LinearMap.tensorComponent (tangentFunctional Bfine D) (Af.adjoint.coact v) =
        ⁅Af.inclusion D, v⁆ :=
    (LinearMap.congr_fun
      ((quaternionicResidualOrdinaryAdjointModule s m d₀).differential D) v).symm
  have hFineDifferential := adjointDifferential_of_injective Af Pf Df.incl
    Subtype.val_injective (quaternionicResidualOrdinaryParabolicPair_inclusion s m d₀)
      (quaternionicResidualOrdinaryParabolicPair_adjoint s m d₀) hAmbientDifferential
  have hLeviDifferential := adjointDifferential_of_injective Af Kf
    (quaternionicResidualOrdinaryLevi s m d₀).incl Subtype.val_injective
      (quaternionicResidualOrdinaryLeviPair_inclusion s m d₀)
        (quaternionicResidualOrdinaryLeviPair_adjoint s m d₀) hAmbientDifferential
  have hRelativeDifferential := adjointDifferential_of_injective Pf relativePair toFine
    (fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg Df.incl he))) hToFineTangent
      hToFineAdjoint hFineDifferential
  have hCoarseBracket : EnvelopingCoaction.PreservesBracket Qc.adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective _ _
      (quaternionicResidualOrdinaryAmbient_preservesBracket s m d₀)
        Lc.incl Subtype.val_injective hLcAdjoint
  let relativeProjection := (quaternionicResidualOrdinaryLeviProjection s m d₀).comp toFine
  let relativeData : SectionFour.RelativeNormalizedInductionData
      (A := quaternionicResidualOrdinaryCompactCoordinates s m c) (B := Bfine)
      (g := Lc) (l := quaternionicResidualOrdinaryLevi s m d₀) Kc Kf := by
    refine SectionFour.relativeDataOfProjection
      (A := quaternionicResidualOrdinaryCompactCoordinates s m c) (B := Bfine)
      (g := Lc) (l := quaternionicResidualOrdinaryLevi s m d₀) Kc Kf Qc
      (SectionFour.coordinatePairRestriction Kc compactRestriction) Srel relativePair
        rfl hRelativeAdjoint relativeProjection ?_ ?_ hCoarseBracket ?_
          hRelativeDifferential ?_ hLeviDifferential
    · exact (congrArg (quaternionicResidualOrdinaryLeviProjection s m d₀).comp
        hToFineTangent).trans
          (quaternionicResidualOrdinaryRelativeData s m d₀).projection_inclusion
    · exact hComposeColinear toFine.toLinearMap
        (quaternionicResidualOrdinaryLeviProjection s m d₀).toLinearMap hToFineAdjoint
        (quaternionicResidualOrdinaryLeviProjection_adjoint s m d₀)
    · exact EnvelopingCoaction.preservesBracket_of_injective _ _ hCoarseBracket
        Srel.incl Subtype.val_injective hRelativeAdjoint
    · exact EnvelopingCoaction.preservesBracket_of_injective _ _
        (quaternionicResidualOrdinaryAmbient_preservesBracket s m d₀)
        (quaternionicResidualOrdinaryLevi s m d₀).incl Subtype.val_injective
        (quaternionicResidualOrdinaryLeviPair_adjoint s m d₀)
  let radicalEmbedding := Lc.incl.toLinearMap.comp relativeData.radicalEmbedding
  have hRadicalRange (v : g) : v ∈ LinearMap.range radicalEmbedding ↔
      v ∈ quaternionicResidualOrdinaryRadical s m d₀ ∧ v ∈ Lc := by
    constructor
    · rintro ⟨u, rfl⟩
      have hu : relativeData.radicalEmbedding u ∈ LinearMap.range relativeData.radicalEmbedding :=
        ⟨u, rfl⟩
      have hmem := congrArg (fun N : Submodule ℂ Lc ↦ relativeData.radicalEmbedding u ∈ N)
        relativeData.radical_range
      have hu := hmem.mp hu
      obtain ⟨v, hv, he⟩ := hu
      have hFineRadical : (toFine v).val ∈ quaternionicResidualOrdinaryRadical s m d₀ :=
        (quaternionicResidualOrdinaryLeviProjection_kernel s m d₀ (toFine v)).mp hv
      refine ⟨?_, (relativeData.radicalEmbedding u).property⟩
      exact (congrArg (fun z : Lc ↦ z.val ∈ quaternionicResidualOrdinaryRadical s m d₀) he).mp
        hFineRadical
    · rintro ⟨hv, hLc⟩
      let u : Srel := ⟨⟨v, hLc⟩, quaternionicResidualOrdinaryRadical_le_parabolic s m d₀ hv⟩
      have hu : u.val ∈ LinearMap.range relativeData.radicalEmbedding := by
        refine (congrArg (fun N : Submodule ℂ Lc ↦ u.val ∈ N) relativeData.radical_range).mpr ?_
        exact ⟨u, (quaternionicResidualOrdinaryLeviProjection_kernel s m d₀ (toFine u)).mpr hv, rfl⟩
      obtain ⟨w, hw⟩ := hu
      exact ⟨w, congrArg Subtype.val hw⟩
  have hLeviReal (v : g) (hv : v ∈ Lc) : complexificationConjugation g₀ v ∈ Lc := by
    change ⁅H c, v⁆ = 0 at hv
    change ⁅H c, complexificationConjugation g₀ v⁆ = 0
    have hH : complexificationConjugation g₀ (H c) = H c := by
      simp only [H, complexificationConjugation_tmul, map_one]
    calc
      ⁅H c, complexificationConjugation g₀ v⁆ =
          ⁅complexificationConjugation g₀ (H c), complexificationConjugation g₀ v⁆ := by rw [hH]
      _ = complexificationConjugation g₀ ⁅H c, v⁆ :=
        ((complexificationConjugation g₀).map_lie _ _).symm
      _ = 0 := by rw [hv, map_zero]
  have hInnerTrace (D : AlgebraicGroupLieAlgebra ℂ Bfine) :
      LinearMap.trace ℂ relativeData.radical.V
        (relativeData.radical.action (relativeData.parabolicPair.inclusion D)) = 0 := by
    let V := LinearMap.range radicalEmbedding
    let E := LinearEquiv.ofInjective radicalEmbedding
      (Subtype.val_injective.comp relativeData.radical_injective)
    let T := relativeData.radical.action (relativeData.parabolicPair.inclusion D)
    let T' := E.conj T
    let Z : g := Af.inclusion D
    have hZ : complexificationLieEquiv
        (originalQuaternionicSymplecticCartanPair (s + m) s).theta Z = Z := by
      let K := originalQuaternionicSymplecticCartanPair (s + m) s
      have hk : K.inclusion.range = K.k := K.range_eq_fixed
      have hz : Z ∈ K.inclusion.range := ⟨coordinateTangentMap rfine D, rfl⟩
      exact K.complexificationTheta_fixed
        ((congrArg (fun L : LieSubalgebra ℂ g ↦ Z ∈ L) hk).mp hz)
    have hReal (v : g) (hv : v ∈ V) : complexificationConjugation g₀ v ∈ V := by
      obtain ⟨hr, hl⟩ := (hRadicalRange v).mp hv
      exact (hRadicalRange _).mpr
        ⟨quaternionicResidualOrdinaryRadical_conjugation s m d₀ v hr, hLeviReal v hl⟩
    have hT (v : V) : (T' v).val = ⁅Z, v.val⁆ := by
      have ha := relativeData.radical_action (relativeData.parabolicPair.inclusion D) (E.symm v)
      have he : radicalEmbedding (E.symm v) = v.val :=
        congrArg Subtype.val (E.apply_symm_apply v)
      exact (congrArg Lc.incl ha).trans
        (show ⁅(Qc.inclusion D).val, radicalEmbedding (E.symm v)⁆ = ⁅Z, v.val⁆ from
          congrArg₂ (fun x y : g ↦ ⁅x, y⁆) (hLcTangent D) he)
    have hTrace := (originalQuaternionicSymplecticCartanPair (s + m) s).compact_trace_zero_on_real_subspace
      V hReal Z hZ T' hT
    rw [LinearMap.trace_conj' T E] at hTrace
    exact hTrace
  let Nc := quaternionicResidualOrdinaryNormalizedData s m c
  let Nf := quaternionicResidualOrdinaryNormalizedData s m d₀
  have hBracket : EnvelopingCoaction.PreservesBracket Kc.adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective _ _
      (quaternionicResidualOrdinaryAmbient_preservesBracket s m c)
      Lc.incl Subtype.val_injective (quaternionicResidualOrdinaryLeviPair_adjoint s m c)
  have hpar : relativeData.parabolic = Nf.parabolicData.parabolic.comap Lc.incl := rfl
  have hproj : relativeData.projection = Nf.parabolicData.projection.comp toFine := rfl
  have hsquare (z : ambientCoordinates) :
      relativeData.compact.coordinate (Nc.parabolicData.compact.coordinate z) =
        Nf.parabolicData.compact.coordinate z :=
    (congrArg compactRestriction (DFunLike.congr_fun
      (quaternionicResidualOrdinaryNormalizedData_compact_coordinate s m c) z)).trans
        ((DFunLike.congr_fun hCompactSquare z).trans (DFunLike.congr_fun
          (quaternionicResidualOrdinaryNormalizedData_compact_coordinate s m d₀) z).symm)
  exact stage_of_relative_parabolic (coarse := Lc)
    (fine := quaternionicResidualOrdinaryLevi s m d₀)
    Nc Nf relativeData hInnerTrace hBracket hFineLeCoarse hpar
      toFine (fun _ ↦ rfl) hproj hsquare

end ClassicalFPP.SectionFive
