import AlgebraicFPP.Symplectic.EndJointRow
import AlgebraicFPP.Symplectic.EndLowestDifferential
import AlgebraicFPP.Symplectic.EndTensorIrreducible
import AlgebraicFPP.Symplectic.ChamberWallKernel
import AlgebraicFPP.Symplectic.ChamberGallery
import AlgebraicFPP.Symplectic.ChamberDetectingFactors
import AlgebraicFPP.Symplectic.ChamberEndInvariant
import AlgebraicFPP.Symplectic.ChamberEndUnique
import AlgebraicFPP.Symplectic.ChamberPositiveDegree
import AlgebraicFPP.Symplectic.ChamberPairAction
import AlgebraicFPP.Symplectic.ChamberDefiningQuotient
import AlgebraicFPP.Symplectic.ChamberPairedLine
import AlgebraicFPP.Symplectic.ChamberEndCriterion
import AlgebraicFPP.Symplectic.ChamberSignedBound
import AlgebraicFPP.Symplectic.ChamberJointDegree
import AlgebraicFPP.Symplectic.ChamberContraction
import AlgebraicFPP.Symplectic.ChamberLowestKernel
import AlgebraicFPP.Symplectic.ChamberEndTangent
import AlgebraicFPP.Symplectic.ChamberResidualProjection
import ClassicalFPP.HermitianLieConstituentDetection
import ClassicalFPP.SectionThreeLocalFactors
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation

/-! The end-root case of injectivity on the detecting compact type. -/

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
open Chamber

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
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => points ℝ (Spec (CommRingCat.of R[r])) ℝ

private local instance deformationPointTopology (r : ℕ) : TopologicalSpace K[r] :=
  realPointsTopology (Spec (CommRingCat.of R[r]))
private local instance deformationPointTopologicalGroup (r : ℕ) : IsTopologicalGroup K[r] :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of R[r]))
private local instance deformationPointT2 (r : ℕ) : T2Space K[r] :=
  realPoints_t2Space (Spec (CommRingCat.of R[r]))
private local instance deformationPointCompact (r : ℕ) : CompactSpace K[r] :=
  compactSpace_quaternionicCompactRealPoints r
private local instance deformationProductMeasurable (r t : ℕ) : MeasurableSpace (K[r] × K[t]) :=
  borel _
private local instance deformationProductBorel (r t : ℕ) : BorelSpace (K[r] × K[t]) := ⟨rfl⟩
private local instance deformationDomainGroup
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N : Subrepresentation ρ) : AddCommGroup N.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N.toSubmodule

set_option maxHeartbeats 515000 in
private theorem end_local_action {s m : ℕ} {lam : Weight s}
    (F : QuaternionicDeformationParameters s m lam) (hs : 0 < s)
    (KS : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam F.exponentsAt))
    (hKSlocality : QuaternionicKnappSteinRankOneLocality s m lam F.exponentsAt KS)
    (t : Ray) (a₁ a₂ : QuaternionicOrdinaryChamber s)
    (hStep : KS.regular t.val a₁ a₂) (he : a₂ = quaternionicFirstEndChamber s a₁) :
      (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
        a₁ (quaternionicFirstEndInclusion s m hs)).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
        a₂ (quaternionicFirstEndInclusion s m hs)).comp
        (Representations.linearMap (KS.operator t.val a₁
          a₂ hStep))).ker := by
  subst a₂
  exact hKSlocality.2 hs t.val a₁ hStep

set_option allowUnsafeReducibility true in
attribute [local irreducible] Chamber.endTensorFrobeniusMap quaternionicLineComplexHighest
set_option maxHeartbeats 10100000 in
/-- A normalized intertwining operator at an end root has zero kernel
on the multiplicity space of the prescribed detecting compact type. -/
theorem end_root_kernel (n m : ℕ) :
    let s := n + 1
    let g₀ := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
    let g := ℂ ⊗[ℝ] g₀
    let globalCoordinates := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
    ∀ (lam : Weight s) (hlam : Antitone lam)
    (F : QuaternionicDeformationParameters s m lam) (hs : 0 < s)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
    (σ : Fin s ⊕ Fin s)
    (hAdmissible : Antitone (minusculeShift lam σ) ∧ ∀ i, 0 ≤ minusculeShift lam σ i)
    (hDetectingShiftCases : (minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
      (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hτweight : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight τ
      (originalQuaternionicCompactWeightEquiv (s + m) s
        (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
          minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ))),
    let chamberFamily := quaternionicChamberStandardFamily s m lam F.exponentsAt
    ∀ (KS : AlgebraicKnappSteinFamily chamberFamily)
    (hKSlocality : QuaternionicKnappSteinRankOneLocality s m lam F.exponentsAt KS)
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Ray) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ globalCoordinates V),
        letI := c
        letI := (chamberFamily u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ globalCoordinates V (chamberFamily u.val a).V),
          (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)
    (t : Ray) (a₁ a₂ : QuaternionicOrdinaryChamber s) (hStep : KS.regular t.val a₁ a₂)
    (wallP wallQ : Fin s ⊕ Fin s) (hwall : ActiveWall F t a₁ a₂ wallP wallQ)
    (hIsEnd : Sum.elim id id wallP = Sum.elim id id wallQ),
    WallHasZeroKernel F t δ τ KS a₁ a₂ hStep := by
  classical
  intro s g₀ g globalCoordinates lam hlam F hs δ hδ σ hAdmissible hDetectingShiftCases τ hτweight
  intro chamberFamily KS hKSlocality hChamberEvaluationInjective t a₁ a₂ hStep
    wallP wallQ hwall hIsEnd
  letI : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
    quaternionicResidualOrdinaryLeviPresentation s m _
  letI chamberTensorGroup (degrees : Weight s) :
      AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let chamberCompactReordering := Chamber.chamberCompactReordering (s := s) m
  have hFirstEndCompactReordering := Chamber.hFirstEndCompactReordering (s := s) (m := m)
  refine (Chamber.detecting_factors s m hs lam σ hAdmissible τ hτweight).elim
    fun detectingPositive hp₀ ↦ ?_
  refine hp₀.elim fun detectingNegative hn₀ ↦ ?_
  refine hn₀.elim fun detectingPositiveRow hp₁ ↦ ?_
  refine hp₁.elim fun detectingNegativeRow hd₀ ↦ ?_
  have hDetectingProduct := hd₀.1
  have hDetectingPositiveDegree := hd₀.2.1
  have hDetectingNegativeCast := hd₀.2.2.1
  have hDetectingPositiveHighest := hd₀.2.2.2.1
  have hDetectingNegativeHighest := hd₀.2.2.2.2
  have hDetectingFactorHighest :=
    originalQuaternionic_productType_highest_equations_all_ranks (s + m) s
      detectingPositive detectingNegative τ hDetectingProduct _ _ hτweight
  letI := detectingPositive.action
  letI := detectingNegative.action
  letI := τ.action
  letI := productRationalTensor detectingPositive.action detectingNegative.action
  letI chamberCoaction (a : QuaternionicOrdinaryChamber s) := (chamberFamily t.val a).coaction
  let detectingTensorAction := Chamber.detectingTensorAction detectingPositive detectingNegative
  let chamberUntwistedTensorVector := Chamber.chamberUntwistedTensorVector detectingPositive detectingNegative τ hDetectingProduct
  let endCoefficientProjection := Chamber.endCoefficientProjection lam
  let endTensorFrobeniusMap := Chamber.endTensorFrobeniusMap F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  have hEndTensorFrobeniusLine := Chamber.hEndTensorFrobeniusLine F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  have hEndTensorHighest := Chamber.hEndTensorHighest F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  have hEndTensorOriginalEvaluation := Chamber.hEndTensorOriginalEvaluation F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  let endTensorPositiveBlocks := Chamber.endTensorPositiveBlocks (n := n) m
  let endTensorNegativeBlocks := Chamber.endTensorNegativeBlocks (n := n)
  let endTensorLocalHom := Chamber.endTensorLocalHom (n := n) m
  let endTensorLocalLie := Chamber.endTensorLocalLie (n := n) m
  have hEndLocalPairedLine := Chamber.hEndLocalPairedLine (n := n) (m := m)
  have hEndComplementCommutes := Chamber.hEndComplementCommutes (n := n) (m := m)
  have hEndLocalTotalOriginal := Chamber.hEndLocalTotalOriginal (n := n) (m := m)
  have hEndPositiveTotalCubic := Chamber.hEndPositiveTotalCubic (n := n) (m := m)
  have hEndChamberVectorPositiveAction := Chamber.hEndChamberVectorPositiveAction detectingPositive detectingNegative τ hDetectingProduct
  have hEndChamberVectorNegativeAction := Chamber.hEndChamberVectorNegativeAction detectingPositive detectingNegative τ hDetectingProduct
  let endTensorLocalEquiv := Chamber.endTensorLocalEquiv (n := n) m
  let endPositiveStandardEquiv := Chamber.endPositiveStandardEquiv m
  let endTensorLocalAdjoint := Chamber.endTensorLocalAdjoint (n := n) m
  have hEndFrobeniusResidualCartan := Chamber.hEndFrobeniusResidualCartan F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  let endDefiningLine := Chamber.endDefiningLine m
  let endComplementPair := Chamber.endComplementPair (n := n) m
  let endLocalTotalPair := Chamber.endLocalTotalPair (n := n) m
  let endCompactProductInclusion := Chamber.endCompactProductInclusion m
  let endPositiveCompactInclusion := Chamber.endPositiveCompactInclusion m
  have hEndLowestPositiveAction :=
    @end_lowest_action n m (Fin δ.dim → ℂ) _ _ δ.action
      (end_lowest_on_type n m lam hs δ hδ)
  have hEndChamberSplitEvaluation := Chamber.hEndChamberSplitEvaluation F t
  have hEndChamberSpectralEvaluation := Chamber.hEndChamberSpectralEvaluation F t
  have hEndPositiveCoefficientUnique := Chamber.hEndPositiveCoefficientUnique F t
  let endNoncompactSlice := Chamber.endNoncompactSlice m
  let endPositiveDefining := Chamber.endPositiveDefining m
  let endPositiveE := Chamber.endPositiveE m
  let endPositiveF := Chamber.endPositiveF m
  let endNegativeE := Chamber.endNegativeE
  let endSplit := Chamber.endSplit m
  let endPositiveSymplecticTensor := Chamber.endPositiveSymplecticTensor m
  let endPositiveBasisTensor := Chamber.endPositiveBasisTensor m
  let endPositiveContraction (a : QuaternionicOrdinaryChamber s)
      (w : Fin 1 ⊕ Fin 1 → ℂ) (f : endPositiveDefining →ₗ[ℂ] (chamberFamily t.val a).V) :
      endPositiveDefining ⊗[ℂ] endPositiveDefining →ₗ[ℂ] (chamberFamily t.val a).V :=
    TensorProduct.lift
      { toFun := fun v ↦ ((chamberFamily t.val a).action
          (quaternionicFirstEndInclusion s m hs (endNoncompactSlice w v))).comp f
        map_add' := fun v u ↦ LinearMap.ext fun z ↦ by
          simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
        map_smul' := fun c v ↦ LinearMap.ext fun z ↦ by
          simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hEndPositiveContraction_tmul (a : QuaternionicOrdinaryChamber s)
      (w : Fin 1 ⊕ Fin 1 → ℂ) (f : endPositiveDefining →ₗ[ℂ] (chamberFamily t.val a).V)
      (v u : endPositiveDefining) :
      endPositiveContraction a w f (v ⊗ₜ[ℂ] u) = (chamberFamily t.val a).action
        (quaternionicFirstEndInclusion s m hs (endNoncompactSlice w v)) (f u) :=
    TensorProduct.lift.tmul _ _
  have hMovingOneNegative := @Chamber.hMovingOneNegative s m lam F σ hDetectingShiftCases
  have hEndScalar := @Chamber.hEndScalar s m lam F t
  let endPositiveToStandard := Chamber.endPositiveToStandard m
  letI := δ.action
  letI := τ.action
  letI := (chamberFamily t.val a₁).coaction
  letI := (chamberFamily t.val a₂).coaction
  refine fun lowestMap normalizingScalar _ hLowestFrobeniusSurjective
    hLowestNormalized kernelMap hKernelNonzero hNormalizedKernelPoint ↦ ?_
  have hLowestAtUnitSurjective : Function.Surjective
      (fun v : Fin δ.dim → ℂ ↦ quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
        a₁ (lowestMap v)) := by
    exact Function.Surjective.of_comp
      (g := (pointRepresentation δ.action) (chamberCompactReordering a₁))
      hLowestFrobeniusSurjective
  have hNormalizedKernelStable (X : g)
      (v : (chamberFamily t.val a₁).V) :
      let A := normalizingScalar⁻¹ • KS.operator t.val a₁
        a₂ hStep
      Representations.linearMap A v = 0 →
        Representations.linearMap A ((chamberFamily t.val a₁).action X v) = 0 := by
    intro A hv
    let D := (chamberFamily t.val a₂).action X
    exact ((Representations.morphism_intertwines A).1 X v).trans
      ((congrArg D hv).trans D.map_zero)
  let wallU := Sum.elim id id wallP
  let wallV := Sum.elim id id wallQ
  have hEndChamberIdentity := hwall.2.2.1
  have hEndOriginalData (hEnd : wallU = wallV) :
      quaternionicChamberDegrees a₁ lam 0 = lam wallU ∧
        quaternionicChamberExponents a₁ (F.exponentsAt t.val) 0 =
          F.exponentsAt t.val wallU := by
    have hfirst := (hEndChamberIdentity hEnd).1
    have hunit := (hEndChamberIdentity hEnd).2.2.1
    have hinv : a₁.1.symm 0 = wallU := by
      apply a₁.1.injective
      rw [Equiv.apply_symm_apply, hfirst]
    constructor <;> simp only [quaternionicChamberDegrees, quaternionicChamberExponents,
      hinv, hunit, Units.val_one, Int.cast_one, one_mul]
  have hEndActualScalar (hEnd : wallU = wallV) :
      let k := quaternionicChamberDegrees a₁ lam 0
      let v := quaternionicChamberExponents a₁ (F.exponentsAt t.val) 0
      let κ : ℝ := if k = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)
      ((κ : ℂ) - v) / (κ + v) ≠ 0 := by
    dsimp only
    rw [(hEndOriginalData hEnd).1, (hEndOriginalData hEnd).2]
    exact hEndScalar (hEndChamberIdentity hEnd).2.1
  have hEndAdjacentLocality (hEnd : wallU = wallV) :=
    end_local_action F hs KS hKSlocality t a₁ a₂ hStep (hEndChamberIdentity hEnd).2.2.2
  have hEndLowestSpansPositiveCoefficients
      (z : (chamberFamily t.val a₁).V)
      (hz : ∀ X, (chamberFamily t.val a₁).action
        (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) z = 0) :
      ∃ v : Fin δ.dim → ℂ,
        quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          a₁ (quaternionicFirstEndInclusion s m hs) z =
        quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
          a₁ (quaternionicFirstEndInclusion s m hs) (lowestMap v) := by
    refine (hLowestAtUnitSurjective
      (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a₁ z)).elim fun v hv ↦ ?_
    exact ⟨v, hEndPositiveCoefficientUnique a₁ z (lowestMap v)
      hz (fun X ↦ hEndLowestPositiveAction (chamberFamily t.val a₁) lowestMap X v) hv.symm⟩
  have hEndPositiveKernelEvaluationZero (hEnd : wallU = wallV)
      (z : (chamberFamily t.val a₁).V)
      (hz : ∀ X, (chamberFamily t.val a₁).action
        (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) z = 0)
      (hA : Representations.linearMap (normalizingScalar⁻¹ • KS.operator t.val
        a₁ a₂ hStep) z = 0) :
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
        a₁ z = 0 := by
    let a := a₁
    let b := a₂
    let j := quaternionicFirstEndInclusion s m hs
    refine (hEndLowestSpansPositiveCoefficients z hz).elim fun v hv ↦ ?_
    have hunit := (Chamber.hCoefficientOne F t j a z).symm.trans
      ((LinearMap.congr_fun hv 1).trans (Chamber.hCoefficientOne F t j a (lowestMap v)))
    have hb : chamberCompactReordering a₂ =
        chamberCompactReordering a₁ := by
      exact (congrArg chamberCompactReordering (hEndChamberIdentity hEnd).2.2.2).trans
        (hFirstEndCompactReordering a₁)
    have hreorder : (pointRepresentation δ.action) (chamberCompactReordering a₁ *
        (chamberCompactReordering a₂)⁻¹) v = v := by
      rw [hb, mul_inv_cancel]
      exact LinearMap.congr_fun (pointRepresentation δ.action).map_one v
    have h0 := kernel_lowest_reordering F t KS δ j a b hStep
      (hEndAdjacentLocality hEnd) normalizingScalar hLowestNormalized lowestMap v z hv hA
    exact hunit.trans ((congrArg (fun u ↦ quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
      a (lowestMap u)) hreorder.symm).trans h0)
  have hEndKernelContractionEvaluationZero (hEnd : wallU = wallV)
      (w : Fin 1 ⊕ Fin 1 → ℂ)
      (f : endPositiveDefining →ₗ[ℂ] (chamberFamily t.val a₁).V)
      (hf : ∀ X u, f (minusculeDefiningLieHom X u) =
        (chamberFamily t.val a₁).action
          (quaternionicFirstEndInclusion s m hs (endPositiveCompactInclusion X)) (f u))
      (hA : ∀ u, Representations.linearMap (normalizingScalar⁻¹ • KS.operator t.val
        a₁ a₂ hStep) (f u) = 0) :
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
        a₁
          (endPositiveContraction a₁ w f endPositiveSymplecticTensor) = 0 := by
    let a := a₁
    let C := endPositiveContraction a w f
    let j := quaternionicFirstEndInclusion s m hs
    let R := (chamberFamily t.val a).action.comp j
    let A := normalizingScalar⁻¹ • KS.operator t.val a a₂ hStep
    exact invariant_contraction R (Representations.linearMap A)
      (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a)
      endPositiveCompactInclusion (endNoncompactSlice w) (fun X ↦ minusculeDefiningLieHom X)
      f C endPositiveSymplecticTensor (hEndPositiveContraction_tmul a w f)
      (fun X v ↦ hEndNoncompactPositiveBracket X v w) hf hEndPositiveSymplecticTensor_fixed hA
      (fun X v ↦ hNormalizedKernelStable (j X) v) (hEndPositiveKernelEvaluationZero hEnd)
  have hEndKernelPositiveEvaluationZero (hEnd : wallU = wallV)
      (v : Fin τ.dim → ℂ)
      (hv : ∀ X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ,
        TauCeti.Comodule.coactComponent
          (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0)))) v = 0) :
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
        a₁ (kernelMap v) = 0 := by
    apply hEndPositiveKernelEvaluationZero hEnd (kernelMap v) _ (hNormalizedKernelPoint v)
    intro X
    have he := quaternionicFirstEndCompactMap_intertwines n m
      (chamberFamily t.val a₁) kernelMap
        ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0)) v
    exact he.trans ((congrArg kernelMap.toLinearMap (hv X)).trans (map_zero kernelMap.toLinearMap))
  have hEndKernelPositiveTensorZero (hEnd : wallU = wallV)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
      (hw : ∀ X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ,
        detectingTensorAction
          (endTensorLocalHom a₁ (X, 0)) w = 0) :
      endTensorFrobeniusMap a₁ kernelMap w = 0 := by
    have hfixed (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
        TauCeti.Comodule.coactComponent
          (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)) (quaternionicFirstEndCompactTangent n m
            ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, 0))))
          (chamberUntwistedTensorVector a₁ w) = 0 := by
      exact (hEndChamberVectorPositiveAction a₁ X w).trans
        ((congrArg (chamberUntwistedTensorVector a₁) (hw X)).trans
          (map_zero (chamberUntwistedTensorVector a₁)))
    exact (hEndTensorOriginalEvaluation a₁ kernelMap w).trans
      ((congrArg (endCoefficientProjection a₁) (hEndKernelPositiveEvaluationZero hEnd _ hfixed)).trans
        (map_zero (endCoefficientProjection a₁)))
  have hEndInducingSmall (hEnd : wallU = wallV) :
      quaternionicChamberDegrees a₁ lam 0 ≤ 1 := by
    rw [(hEndOriginalData hEnd).1]
    exact F.moving_degree wallU (hEndChamberIdentity hEnd).2.1
  have hEndInducingMinus (hEnd : wallU = wallV)
      (hk : quaternionicChamberDegrees a₁ lam 0 = 1) :
      minusculeShiftDegree σ = -1 := by
    exact hMovingOneNegative (hEndChamberIdentity hEnd).2.1
      ((hEndOriginalData hEnd).1.symm.trans hk)
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
      (Fin detectingPositive.dim → ℂ) := LieRingModule.compLieHom _
    (quaternionicCompactMatrixLieHom (s + m) detectingPositive.action)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
      (Fin detectingPositive.dim → ℂ) := LieModule.compLieHom _
    (quaternionicCompactMatrixLieHom (s + m) detectingPositive.action)
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin s) ℂ)
      (Fin detectingNegative.dim → ℂ) := LieRingModule.compLieHom _
    (quaternionicCompactMatrixLieHom s detectingNegative.action)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin s) ℂ)
      (Fin detectingNegative.dim → ℂ) := LieModule.compLieHom _
    (quaternionicCompactMatrixLieHom s detectingNegative.action)
  let actionP := quaternionicCompactMatrixLieHom (s + m) detectingPositive.action
  let actionN := quaternionicCompactMatrixLieHom s detectingNegative.action
  let actionPair := Chamber.pairAction actionP actionN
  letI : LieRingModule
      (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    LieRingModule.compLieHom _ actionPair
  letI : LieModule ℂ
      (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    LieModule.compLieHom _ actionPair
  have hDetectingTensorLieLinear : actionPair.toLinearMap = detectingTensorAction :=
    Chamber.pairAction_linear actionP actionN
  letI endLocalTensorRing (a : QuaternionicOrdinaryChamber s) :
      LieRingModule (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    LieRingModule.compLieHom _ (endTensorLocalLie a).incl
  letI endLocalTensorModule (a : QuaternionicOrdinaryChamber s) :
      LieModule ℂ (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :=
    LieModule.compLieHom _ (endTensorLocalLie a).incl
  let endComplementEnd (a : QuaternionicOrdinaryChamber s) :
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ⁅ℂ,endTensorLocalLie a⁆
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) := by
    let A := actionPair
    refine { A (endComplementPair a) with map_lie' := fun {X v} ↦ ?_ }
    have hz : ⁅A (endComplementPair a), A X.val⁆ = 0 :=
      (A.map_lie _ _).symm.trans
        ((congrArg A (hEndComplementCommutes a X)).trans A.map_zero)
    exact sub_eq_zero.mp (congrArg (fun T : Module.End ℂ
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) ↦ T v) hz)
  let endComplementWeightSpace (a : QuaternionicOrdinaryChamber s) (b : ℕ) :=
    (endComplementEnd a - (b : ℂ) • LieModuleHom.id).ker
  have hEndComplementWeightMem (a : QuaternionicOrdinaryChamber s) (b : ℕ)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      w ∈ endComplementWeightSpace a b ↔
        detectingTensorAction (endComplementPair a) w = (b : ℂ) • w := by
    have he := congrArg (fun T ↦ T (endComplementPair a) w) hDetectingTensorLieLinear
    change (actionPair (endComplementPair a) w - (b : ℂ) • w = 0) ↔ _
    exact sub_eq_zero.trans (iff_of_eq (congrArg (fun z ↦ z = (b : ℂ) • w) he))
  have hEndDetectedConstituent (a : QuaternionicOrdinaryChamber s)
      (f : TauCeti.Comodule.Hom ℂ globalCoordinates
        (Fin τ.dim → ℂ) (chamberFamily t.val a).V) (hf : f ≠ 0) :
      ∃ T : LieSubmodule ℂ (endTensorLocalLie a)
          ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
        T ≤ endComplementWeightSpace a
          (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j) ∧
        LieModule.IsIrreducible ℂ (endTensorLocalLie a) T ∧
        (endTensorFrobeniusMap a f).comp T.incl.toLinearMap ≠ 0 := by
    let K := endComplementWeightSpace a
      (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin s)), lam j)
    refine (hEndTensorHighest a f hf).elim fun w hw ↦ ?_
    have hwK : w ∈ K := (hEndComplementWeightMem a _ w).mpr hw.2.2
    refine endTensor_irreducible_of_complementary_weight n m detectingPositive detectingNegative a
      (endTensorFrobeniusMap a f) K ?_
    intro hzero
    have he := LinearMap.congr_fun hzero ⟨w, hwK⟩
    have hhighest := hw.2.1.symm.trans he
    apply (one_ne_zero : (1 : ℂ) ≠ 0)
    exact (quaternionicLineFirstCoefficient_highest (quaternionicChamberDegrees a lam 0)).symm.trans
      ((congrArg (quaternionicLineFirstCoefficient (quaternionicChamberDegrees a lam 0)) hhighest).trans
        (map_zero _))
  have hEndPositiveDegreeZeroOrOne (a : QuaternionicOrdinaryChamber s) :=
    Chamber.hEndPositiveDegreeZeroOrOne detectingPositive detectingNegative
      (⟨0, by omega⟩ : Fin (s + m)) rfl hDetectingFactorHighest.1
      (endTensorPositiveBlocks a
        ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val, 0))
      (hEndPositiveTotalCubic a)
  have hEndLocalActionOriginal (a : QuaternionicOrdinaryChamber s)
      (T : LieSubmodule ℂ (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
      (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ)
      (u : T) :
      ((LieModule.toEnd ℂ (endTensorLocalLie a) T) (endTensorLocalEquiv a X) u).val =
        detectingTensorAction (endTensorLocalHom a X) u.val := by
    change actionPair (endTensorLocalHom a X) u.val = _
    exact congrArg (fun A ↦ A (endTensorLocalHom a X) u.val) hDetectingTensorLieLinear
  set_option synthInstance.maxHeartbeats 100000 in
  have hEndPositiveHighestDegreeSmall (a : QuaternionicOrdinaryChamber s)
      (T : LieSubmodule ℂ (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
      let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
        (endTensorLocalEquiv a).toLieHom
      let P := R.comp ((LieHom.inl ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
      ∀ (ξ : Weight (m + 1)) (u : T), u ≠ 0 →
        (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
          minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) →
        (∑ j, ξ j) = 0 ∨ (∑ j, ξ j) = 1 := by
    intro R P ξ u hu hcartan
    let H₁ := (minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val
    have hp : R (H₁, 0) u = ((∑ j, ξ j : ℕ) : ℂ) • u :=
      hPositiveTotalAction R ξ u hcartan
    have hune : u.val ≠ 0 := by intro hzero; exact hu (Subtype.ext hzero)
    apply hEndPositiveDegreeZeroOrOne a (∑ j, ξ j) u.val hune
    have h := (hEndLocalActionOriginal a T (H₁, 0) u).symm.trans (congrArg Subtype.val hp)
    let A := quaternionicCompactMatrixAction (s + m) detectingPositive.action
      (endTensorPositiveBlocks a (H₁, 0))
    let B := (LinearMap.lTensorHom (Fin detectingPositive.dim → ℂ)).comp
      (quaternionicCompactMatrixAction s detectingNegative.action)
    change A.rTensor (Fin detectingNegative.dim → ℂ) u.val +
      B (endTensorNegativeBlocks a 0) u.val = ((∑ j, ξ j : ℕ) : ℂ) • u.val at h
    rw [map_zero, map_zero, LinearMap.zero_apply] at h
    exact (add_zero (A.rTensor (Fin detectingNegative.dim → ℂ) u.val)).symm.trans h
  have hEndPositiveTrivialOriginal (a : QuaternionicOrdinaryChamber s)
      (T : LieSubmodule ℂ (endTensorLocalLie a)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))) :
      let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
        (endTensorLocalEquiv a).toLieHom
      let P := R.comp ((LieHom.inl ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
      (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (u : T), P X u = 0) →
        ∀ (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) (u : T),
          detectingTensorAction (endTensorLocalHom a (X, 0)) u.val = 0 := by
    intro R P htrivial X u
    have h := htrivial (endPositiveStandardEquiv.symm X) u
    change R (endPositiveStandardEquiv (endPositiveStandardEquiv.symm X), 0) u = 0 at h
    rw [LieEquiv.apply_symm_apply] at h
    exact (hEndLocalActionOriginal a T (X, 0) u).symm.trans (congrArg Subtype.val h)
  have hActualEndDetectedConstituent (hEnd : wallU = wallV) :=
    hEndDetectedConstituent a₁ kernelMap hKernelNonzero
  set_option synthInstance.maxHeartbeats 100000 in
  have hActualEndPositiveHighest (hEnd : wallU = wallV) :
      let T := (hActualEndDetectedConstituent hEnd).choose
      let R := (LieModule.toEnd ℂ (endTensorLocalLie a₁) T).comp
        (endTensorLocalEquiv a₁).toLieHom
      let P := R.comp ((LieHom.inl ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
      let Q := R.comp (LieHom.inr ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
      ∃ (r : ℕ) (u : T), u ≠ 0 ∧
          (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
            minusculeSignedWeight (.inl (0 : Fin (m + 1))) H • u) ∧
          (∀ X : minusculePositiveAlgebra m, P X.val u = 0) ∧
          (∀ H : minusculeCartan (I := Fin 1), Q H.val u =
            minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) ∧
          (∀ X : minusculePositiveAlgebra 0, Q X.val u = 0) := by
    intro T R P Q
    letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
    refine Chamber.endPositiveHighest_of_degree (endTensorLocalEquiv a₁) T
      (hActualEndDetectedConstituent hEnd).choose_spec.2.1
      (hEndPositiveHighestDegreeSmall a₁ T) ?_
    intro hzero
    have htrivial := hEndPositiveTrivialOriginal a₁ T hzero
    apply (hActualEndDetectedConstituent hEnd).choose_spec.2.2
    refine LinearMap.ext fun v ↦ ?_
    change endTensorFrobeniusMap a₁ kernelMap v.val = 0
    exact hEndKernelPositiveTensorZero hEnd v.val (fun X ↦ htrivial X v)
  set_option synthInstance.maxHeartbeats 300000 in
  have hActualEndDefiningSymmetricQuotient (hEnd : wallU = wallV) :
      let a := a₁
      let T := (hActualEndDetectedConstituent hEnd).choose
      let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
        (endTensorLocalEquiv a).toLieHom
      let P := R.comp ((LieHom.inl ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
      let Q := R.comp (LieHom.inr ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
      ∃ (r : ℕ)
        (J : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] T),
        Function.Surjective J ∧
        (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) w,
          J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (J w)) ∧
        (∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) w,
          J (TensorProduct.map LinearMap.id
            (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
              Q Y (J w)) ∧
        ((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J ≠ 0 ∧
        (r : ℤ) ≤ (quaternionicChamberDegrees a lam 0 : ℤ) + minusculeShiftDegree σ := by
    intro a T R P Q
    letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
    refine (hActualEndPositiveHighest hEnd).elim fun r hr ↦ hr.elim fun u htop ↦ ?_
    have hu := htop.1
    have hp := htop.2.1
    have hpnil := htop.2.2.1
    have hn := htop.2.2.2.1
    have hnnil := htop.2.2.2.2
    have hlocal : detectingTensorAction (endLocalTotalPair a) u.val = ((1+r : ℕ) : ℂ) • u.val := by
      refine (congrArg (fun X ↦ detectingTensorAction X u.val)
        (hEndLocalTotalOriginal a)).trans ?_
      exact (hEndLocalActionOriginal a T
        ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val,
         (minusculeDiagonal (fun _ : Fin 1 ↦ (1 : ℂ))).val) u).symm.trans
        (congrArg Subtype.val (joint_first_degree R r u hp hn))
    have hrest := (hEndComplementWeightMem a _ u.val).mp
      ((hActualEndDetectedConstituent hEnd).choose_spec.1 u.property)
    have hbound := Chamber.hEndNegativeDegreeBound lam σ detectingPositive detectingNegative
      detectingPositiveRow detectingNegativeRow hDetectingPositiveDegree hDetectingNegativeCast
      hDetectingPositiveHighest hDetectingNegativeHighest a r u.val
      (fun h ↦ hu (Subtype.ext h)) hlocal hrest
    refine (Chamber.defining_symmetric_quotient
      (endTensorLocalEquiv a) T (hActualEndDetectedConstituent hEnd).choose_spec.2.1
      r u hu hp hpnil hn hnnil).elim fun J hJ₀ ↦ ?_
    have hJ := hJ₀.1
    have hpositive := hJ₀.2.1
    have hnegative := hJ₀.2.2
    have hnonzero : ((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J ≠ 0 := by
      intro hzero
      apply (hActualEndDetectedConstituent hEnd).choose_spec.2.2
      refine LinearMap.ext fun v ↦ ?_
      refine (hJ v).elim fun w hw ↦ ?_
      exact (congrArg ((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap)
        hw.symm).trans (LinearMap.congr_fun hzero w)
    exact ⟨r, J, hJ, hpositive, hnegative, hnonzero, hbound⟩
  have hActualEndPairedFrobenius (hEnd : wallU = wallV) :
      let a := a₁
      let T := (hActualEndDetectedConstituent hEnd).choose
      let R := (LieModule.toEnd ℂ (endTensorLocalLie a) T).comp
        (endTensorLocalEquiv a).toLieHom
      let P := R.comp ((LieHom.inl ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp endPositiveStandardEquiv.toLieHom)
      let Q := R.comp (LieHom.inr ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
      ∃ (r : ℕ)
        (J : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] T),
        Function.Surjective J ∧
        (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) w,
          J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (J w)) ∧
        (∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) w,
          J (TensorProduct.map LinearMap.id
            (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
              Q Y (J w)) ∧
        (((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J).comp
          (TensorProduct.map endDefiningLine LinearMap.id) ≠ 0 ∧
        (let fline := (((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J).comp
          (TensorProduct.map endDefiningLine LinearMap.id)
         ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) z,
           fline (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id z +
             TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) z) =
             quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X
               (fline z)) ∧
        (r : ℤ) ≤ (quaternionicChamberDegrees a lam 0 : ℤ) + minusculeShiftDegree σ := by
    intro a T R P Q
    refine (hActualEndDefiningSymmetricQuotient hEnd).elim fun r hdata0 ↦ ?_
    refine (hdata0).elim fun J hdata1 ↦ ?_
    have hJ := hdata1.1
    have hpositive := hdata1.2.1
    have hnegative := hdata1.2.2.1
    have hnonzero := hdata1.2.2.2.1
    have hbound := hdata1.2.2.2.2
    let φ := ((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J
    have hresidual (j : Fin m) w :
        φ (TensorProduct.map
          (minusculeDefiningLieHom (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val)
            LinearMap.id w) = 0 := by
      let X := (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val
      exact (congrArg (fun u : T ↦ endTensorFrobeniusMap a kernelMap u.val)
        (hpositive X w)).trans ((congrArg (endTensorFrobeniusMap a kernelMap)
          (hEndLocalActionOriginal a T (endPositiveStandardEquiv X, 0) (J w))).trans
            (hEndFrobeniusResidualCartan a kernelMap j (J w).val))
    let fline := φ.comp (TensorProduct.map endDefiningLine LinearMap.id)
    have hJfull (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ)
        (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
        (w : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) :
        (J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w +
          TensorProduct.map LinearMap.id
            (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w)).val =
          detectingTensorAction (endTensorLocalHom a (endPositiveStandardEquiv X, Y)) (J w).val := by
      have he : (endPositiveStandardEquiv X, Y) =
          (endPositiveStandardEquiv X, (0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ)) +
          ((0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ), Y) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      have hsplit : R (endPositiveStandardEquiv X, Y) = P X + Q Y :=
        (congrArg R he).trans (map_add R _ _)
      have h : J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w +
          TensorProduct.map LinearMap.id
            (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
          R (endPositiveStandardEquiv X, Y) (J w) := by
        exact (map_add J _ _).trans ((congrArg₂ (· + ·)
          (hpositive X w) (hnegative Y w)).trans
            (LinearMap.congr_fun hsplit.symm (J w)))
      exact (congrArg Subtype.val h).trans
        (hEndLocalActionOriginal a T (endPositiveStandardEquiv X, Y) (J w))
    have hline := intertwines_first_line (k := quaternionicChamberDegrees a lam 0) φ
      (fun X w ↦ by
        have h₂ := hJfull (minusculeLineLieHom (0 : Fin (m + 1)) X)
          (minusculeLineLieHom (0 : Fin 1) X) w
        have h₃ := congrArg (fun D ↦ detectingTensorAction D (J w).val)
          (hEndLocalPairedLine a X)
        exact (congrArg (endTensorFrobeniusMap a kernelMap)
          (h₂.trans h₃)).trans (hEndTensorFrobeniusLine a kernelMap X (J w).val))
    exact ⟨r, J, hJ, hpositive, hnegative,
      hEndFirstLineDetects φ hnonzero hresidual, hline, hbound⟩
  let endDetectedPositiveMap (r : ℕ)
      (T : LieSubmodule ℂ (endTensorLocalLie a₁)
        ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)))
      (J : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] T)
      (z : Sym[ℂ]^r (ℂ × ℂ)) : endPositiveDefining →ₗ[ℂ] (chamberFamily t.val a₁).V :=
    (kernelMap.toLinearMap.comp (chamberUntwistedTensorVector a₁)).comp
      (T.incl.toLinearMap.comp (J.comp
        (((TensorProduct.mk ℂ _ _).flip z).comp endPositiveToStandard.toLinearMap)))
  have hEndKernelContradiction (hEnd : wallU = wallV) : False := by
    let a := a₁
    let T := (hActualEndDetectedConstituent hEnd).choose
    refine (hActualEndPairedFrobenius hEnd).elim fun r hdata0 ↦ ?_
    refine (hdata0).elim fun J hdata1 ↦ ?_
    have hpositive := hdata1.2.1
    have hnegative := hdata1.2.2.1
    have hnonzero := hdata1.2.2.2.1
    have hline := hdata1.2.2.2.2.1
    have hbound := hdata1.2.2.2.2.2
    let fline := (((endTensorFrobeniusMap a kernelMap).comp T.incl.toLinearMap).comp J).comp
      (TensorProduct.map endDefiningLine LinearMap.id)
    have hsmall := small_frobenius_types σ (hEndInducingSmall hEnd)
      (hEndInducingMinus hEnd) r hbound fline hnonzero hline
    have hPositiveAction : ∀ (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (z : Sym[ℂ]^r (ℂ × ℂ)) (u : endPositiveDefining),
        (chamberFamily t.val a).action (quaternionicFirstEndInclusion s m hs
          (endCompactProductInclusion (X, 0))) (endDetectedPositiveMap r T J z u) =
            endDetectedPositiveMap r T J z (minusculeDefiningLieHom X u) := by
      refine endPositiveStandardEquiv.surjective.forall.mpr ?_
      intro Y z u
      let b := endPositiveToStandard u ⊗ₜ[ℂ] z
      have hJ' : (J (endPositiveToStandard
          (minusculeDefiningLieHom (endPositiveStandardEquiv Y) u) ⊗ₜ[ℂ] z)).val =
            detectingTensorAction (endTensorLocalHom a (endPositiveStandardEquiv Y, 0)) (J b).val := by
        exact (congrArg (fun y ↦ (J (y ⊗ₜ[ℂ] z)).val)
          (hEndPositiveToStandardAction Y u)).trans
            ((congrArg Subtype.val (hpositive Y b)).trans
              (hEndLocalActionOriginal a T (endPositiveStandardEquiv Y, 0) (J b)))
      have he := quaternionicFirstEndCompactMap_intertwines n m (chamberFamily t.val a) kernelMap
        ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm
          (endPositiveStandardEquiv Y, 0)) (chamberUntwistedTensorVector a (J b).val)
      exact he.trans (congrArg (fun w ↦ kernelMap w)
        ((hEndChamberVectorPositiveAction a (endPositiveStandardEquiv Y) (J b).val).trans
          (congrArg (chamberUntwistedTensorVector a) hJ'.symm)))
    have hvanish (w : Fin 1 ⊕ Fin 1 → ℂ) (z : Sym[ℂ]^r (ℂ × ℂ)) :
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
          (endPositiveContraction a w (endDetectedPositiveMap r T J z)
            (∑ j, endPositiveBasisTensor j)) = 0 :=
      (congrArg (fun U ↦ quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
        (endPositiveContraction a w (endDetectedPositiveMap r T J z) U))
          hEndPositiveSymplecticTensor_sum.symm).trans
        (hEndKernelContractionEvaluationZero hEnd w (endDetectedPositiveMap r T J z)
          (fun X u ↦ (hPositiveAction X z u).symm)
          (fun u ↦ hNormalizedKernelPoint (chamberUntwistedTensorVector a
            (J (endPositiveToStandard u ⊗ₜ[ℂ] z)).val)))
    have hNegativeAction (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
        (z : Sym[ℂ]^r (ℂ × ℂ)) (u : endPositiveDefining) :
        (chamberFamily t.val a).action (quaternionicFirstEndInclusion s m hs
          (endCompactProductInclusion (0, Y))) (endDetectedPositiveMap r T J z u) =
            endDetectedPositiveMap r T J
              (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r)
                (exchangeSignLieEquiv (Fin 1) Y) z) u := by
      let Y' := exchangeSignLieEquiv (Fin 1) Y
      let b := endPositiveToStandard u ⊗ₜ[ℂ] z
      have hj := hnegative Y' b
      have hJ' := (congrArg Subtype.val hj).trans
        (hEndLocalActionOriginal a T (0, Y') (J b))
      have he := quaternionicFirstEndCompactMap_intertwines n m (chamberFamily t.val a) kernelMap
        ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (0, Y))
          (chamberUntwistedTensorVector a (J b).val)
      exact he.trans (congrArg (fun w ↦ kernelMap w)
        ((hEndChamberVectorNegativeAction a Y (J b).val).trans
          (congrArg (chamberUntwistedTensorVector a) hJ'.symm)))
    let k := quaternionicChamberDegrees a lam 0
    let x : ℂ := quaternionicChamberExponents a (F.exponentsAt t.val) 0
    let endWeight : ℂ := 2 * x + 2 * (m : ℂ) + 3
    let φ := fline
    let u : ℂ × ℂ := (1, 0)
    let v : ℂ × ℂ := (0, 1)
    let Ev := (endCoefficientProjection a).comp
      (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a)
    let A := (chamberFamily t.val a).action.comp (quaternionicFirstEndInclusion s m hs)
    let b := endDetectedPositiveMap r T J
    have hEval (c : ℂ × ℂ) (w : endPositiveDefining)
        (hw : endPositiveToStandard w = endDefiningLine c) (z : Sym[ℂ]^r (ℂ × ℂ)) :
        Ev (b z w) = φ (c ⊗ₜ[ℂ] z) :=
      (hEndTensorOriginalEvaluation a kernelMap
        (J (endPositiveToStandard w ⊗ₜ[ℂ] z)).val).symm.trans
          (congrArg (fun y ↦ endTensorFrobeniusMap a kernelMap (J (y ⊗ₜ[ℂ] z)).val) hw)
    have hEvalE := hEval u (endPositiveE 0) hEndPositiveFirstE
    have hEvalF := hEval v (endPositiveF 0) hEndPositiveFirstF
    have hSpectral (r₀ : ℝ) (hr₀ : 0 < r₀) (Y)
        (hY : ⁅endSplit, ⁅endSplit, Y⁆⁆ = (r₀ : ℂ) ^ 2 • Y) (w : (chamberFamily t.val a).V) :
        (r₀ : ℂ) • Ev (A Y w) + Ev (A ⁅endSplit, Y⁆ w) = 0 := by
      have push {V W : Type} [AddCommMonoid V] [Module ℂ V]
          [AddCommMonoid W] [Module ℂ W] (e : V →ₗ[ℂ] W)
          {u v : V} (h : (r₀ : ℂ) • u + v = 0) :
          (r₀ : ℂ) • e u + e v = 0 := by
        rw [← map_smul, ← map_add, h, map_zero]
      exact push (endCoefficientProjection a)
        (hEndChamberSpectralEvaluation a r₀ hr₀ Y hY w)
    have hCompact (z : Sym[ℂ]^r (ℂ × ℂ)) (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (w : endPositiveDefining) :
        A (endCompactProductInclusion (X, Y)) (b z w) =
          b z (minusculeDefiningLieHom X w) +
          b (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r)
            (exchangeSignLieEquiv (Fin 1) Y) z) w := by
      have h : (X, Y) = (X, 0) + (0, Y) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      let D := A.comp endCompactProductInclusion
      exact (LinearMap.congr_fun ((congrArg D h).trans (map_add D _ _)) (b z w)).trans
        (congrArg₂ (· + ·) (hPositiveAction X z w) (hNegativeAction Y z w))
    have hbzero (w : endPositiveDefining) : b 0 w = 0 := by
      let e := (kernelMap.toLinearMap.comp (chamberUntwistedTensorVector a)).comp
        (T.incl.toLinearMap.comp J)
      exact map_zero (e.comp ((TensorProduct.mk ℂ _ _) (endPositiveToStandard w)))
    refine end_contraction_impossible r k x A Ev b φ hnonzero
      (hsmall.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)) hline
      (hEndActualScalar hEnd) hEvalE hEvalF hSpectral hCompact hbzero ?_ ?_
    · intro z
      let fE (j : Fin (1 + m)) := b z (endPositiveE j)
      have hv := quaternionicResidualOrdinarySplitParabolicElement_val 1 m ![1]
      exact (congrArg (fun Y ↦ Ev (A Y (fE 0))) hv.symm).trans
        ((congrArg (endCoefficientProjection a) (hEndChamberSplitEvaluation a (fE 0))).trans
          (((endCoefficientProjection a).map_smul endWeight
              (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (fE 0))).trans
            (congrArg (fun y ↦ endWeight • y) (hEvalE z))))
    · intro z YE YF fE fF term
      let C := Ev.comp (endPositiveContraction a endNegativeE (b z))
      have hTerm (j : Fin (1 + m)) : C (endPositiveBasisTensor j) = term j :=
        map_sub C (endPositiveE j ⊗ₜ[ℂ] endPositiveF j)
          (endPositiveF j ⊗ₜ[ℂ] endPositiveE j)
      exact (Finset.sum_congr rfl (fun j _ ↦ (hTerm j).symm)).trans
        ((map_sum C endPositiveBasisTensor Finset.univ).symm.trans
          ((congrArg (endCoefficientProjection a) (hvanish endNegativeE z)).trans
            (map_zero (endCoefficientProjection a))))
  exact hEndKernelContradiction hIsEnd

end ClassicalFPP.SectionFive
