import AlgebraicFPP.Symplectic.ChamberExchangeSection
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberExchangeScalar
import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.Symplectic.ExchangeTensorSection
import AlgebraicFPP.Symplectic.ExchangeCoefficientSupport
import AlgebraicFPP.Symplectic.ChamberWallKernel
import AlgebraicFPP.Symplectic.ChamberGallery
import AlgebraicFPP.Symplectic.ChamberDetectingFactors
import AlgebraicFPP.Symplectic.ChamberFrobeniusHighest
import AlgebraicFPP.Symplectic.ChamberExchangeUnique
import AlgebraicFPP.Symplectic.ChamberExchangeAction
import AlgebraicFPP.Symplectic.ChamberExchangeFrame
import AlgebraicFPP.Symplectic.ChamberExchangeRange
import AlgebraicFPP.Symplectic.ChamberTensorCartan
import AlgebraicFPP.Symplectic.ChamberExchangeCriterion
import AlgebraicFPP.Symplectic.ChamberExchangeTransition
import AlgebraicFPP.Symplectic.ChamberLowestKernel
import AlgebraicFPP.Symplectic.ChamberProjectedTensor
import ClassicalFPP.SectionFiveQuaternionicLowestComparison
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation

/-! The exchange-root case of injectivity on the detecting compact type. -/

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

set_option maxHeartbeats 580000 in
private theorem exchange_local_action {s m : ℕ} {lam : Weight s}
    (F : QuaternionicDeformationParameters s m lam)
    (KS : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam F.exponentsAt))
    (hKSlocality : QuaternionicKnappSteinRankOneLocality s m lam F.exponentsAt KS)
    (t : Ray) (a₁ a₂ : QuaternionicOrdinaryChamber s)
    (hStep : KS.regular t.val a₁ a₂) (e : Fin 2 ↪ Fin s) (hadj : (e 0).val = (e 1).val + 1)
    (he : a₂ = quaternionicExchangeChamber s e a₁) :
      (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
        a₁ (exchangeAmbientLieHom s m e)).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val
        a₂ (exchangeAmbientLieHom s m e)).comp
        (Representations.linearMap (KS.operator t.val a₁
          a₂ hStep))).ker := by
  subst a₂
  exact hKSlocality.1 t.val a₁ e hadj hStep

set_option allowUnsafeReducibility true in
attribute [local irreducible] Chamber.chamberTensorFrobeniusMap quaternionicResidualCoefficientHighest

private theorem reordered_eigenvalue {T : Type} [AddCommGroup T] [Module ℂ T]
    (R : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ T) (π : Equiv.Perm (Fin 2))
    (c : ℂ) (h : ∀ u : T, exchangeCasimirOfAction R u = c • u) :
    let R' := R.comp (symplecticCoordinateLieEquiv π).symm.toLieHom
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R'
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R'
    ∀ u : T, exchangeCompactCasimir u = c • u := by
  intro R' u
  exact (LinearMap.congr_fun (exchangeCasimir_reorder R π) u).trans (h u)

set_option maxHeartbeats 2700000 in
/-- A normalized intertwining operator at an exchange root has zero kernel
on the multiplicity space of the prescribed detecting compact type. -/
theorem exchange_root_kernel (n m : ℕ) :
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
    (hIsEnd : Sum.elim id id wallP ≠ Sum.elim id id wallQ),
    WallHasZeroKernel F t δ τ KS a₁ a₂ hStep := by
  classical
  intro s g₀ g globalCoordinates lam hlam F hs δ hδ σ hAdmissible hDetectingShiftCases τ hτweight
  intro chamberFamily KS hKSlocality hChamberEvaluationInjective t a₁ a₂ hStep
    wallP wallQ hwall hIsEnd
  letI : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
    quaternionicResidualOrdinaryLeviPresentation s m _
  letI chamberTensorGroup {r : ℕ} (degrees : Weight r) :
      AddCommGroup (⨂[ℂ] j : Fin r, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  refine (originalQuaternionic_zero_left_factor_of_pos (s + m) n
    (Nat.add_pos_left hs _) δ lam hδ).elim fun lowestNegativeType hlow ↦ ?_
  have hLowestNegativeType := hlow.1
  refine hlow.2.elim fun lowestNegativeCoordinates hLowestNegativeCoordinates ↦ ?_
  -- Reorder the compact inducing coefficient by the permutation part of the chamber
  -- on the original compact module with its prescribed highest weight.
  let lowestUntwistedFrobenius := Chamber.lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates)
  have hLowestUntwistedFrobeniusLineDifferential := Chamber.hLowestUntwistedFrobeniusLineDifferential F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates
  have hLowestUntwistedFrobeniusHighest := Chamber.hLowestUntwistedFrobeniusHighest F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates hChamberEvaluationInjective hδ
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
  letI := detectingPositive.action
  letI := detectingNegative.action
  letI := τ.action
  letI := productRationalTensor detectingPositive.action detectingNegative.action
  letI chamberCoaction (a : QuaternionicOrdinaryChamber s) := (chamberFamily t.val a).coaction
  let detectingTensorAction := Chamber.detectingTensorAction detectingPositive detectingNegative
  let chamberTensorFrobeniusMap := Chamber.chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  let chamberUntwistedTensorVector := Chamber.chamberUntwistedTensorVector detectingPositive detectingNegative τ hDetectingProduct
  proof_checkpoint "exchange: have hExchangeChamberTensorAction"
  have hExchangeChamberTensorAction := Chamber.hExchangeChamberTensorAction F t
    detectingPositive detectingNegative τ hDetectingProduct
  let chamberLowestVector := Chamber.chamberLowestVector (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates)
  have hExchangeChamberLowestAction := Chamber.hExchangeChamberLowestAction F t
    (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates
  have hChamberTensorOriginalEvaluation := Chamber.hChamberTensorOriginalEvaluation F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  have hChamberTensorLine := Chamber.hChamberTensorLine F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  let exchangeFibreCartan := Chamber.exchangeFibreCartan lam
  have hExchangeFibreProjectionInjective := Chamber.hExchangeFibreProjectionInjective lam
  have hExchangeComplementCartanSum := Chamber.hExchangeComplementCartanSum (s := s) (m := m)
  have hExchangeFrobeniusCartan := Chamber.hExchangeFrobeniusCartan F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  have hChamberTensorHighest := Chamber.hChamberTensorHighest F t detectingPositive detectingNegative τ hDetectingProduct hChamberEvaluationInjective
  have hMovingOneNegative := @Chamber.hMovingOneNegative s m lam F σ hDetectingShiftCases
  letI := δ.action
  letI := τ.action
  letI := (chamberFamily t.val a₁).coaction
  letI := (chamberFamily t.val a₂).coaction
  refine fun lowestMap normalizingScalar hLowestMap hLowestFrobeniusSurjective
    hLowestNormalized kernelMap hKernelNonzero hNormalizedKernelPoint ↦ ?_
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
  have hExchangeAdjacentLocality := exchange_local_action F KS hKSlocality t a₁ a₂ hStep
  proof_checkpoint "exchange: have hExchangeLowestFrame"
  have hExchangeLowestFrame := Chamber.hExchangeLowestFrame (n := n)
    lam lowestNegativeType hLowestNegativeType hlam
    (fun w ↦ ∃ c : ℂ, c ≠ 0 ∧
      lowestUntwistedFrobenius a₁ lowestMap w =
        c • quaternionicResidualCoefficientHighest lam)
    (fun w hw hWeight ↦ hLowestUntwistedFrobeniusHighest _ lowestMap w hLowestMap hw hWeight)
  proof_checkpoint "exchange: have hExchangeKernelEvaluationOnLowest"
  have hExchangeKernelEvaluationOnLowest
      {V : Type} [AddCommGroup V] [Module ℂ V]
      (e : Fin 2 ↪ Fin s) (hadj : (e 0).val = (e 1).val + 1)
      (he : a₂ = quaternionicExchangeChamber s e a₁)
      (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V)
      (f : V →ₗ[ℂ] (chamberFamily t.val a₁).V)
      (j : V →ₗ[ℂ] (Fin δ.dim → ℂ))
      (hf : ∀ X v, f (ρ X v) = (chamberFamily t.val a₁).action
        (exchangeAmbientLieHom s m e X.val) (f v))
      (hj : ∀ X v, lowestMap (j (ρ X v)) = (chamberFamily t.val a₁).action
        (exchangeAmbientLieHom s m e X.val) (lowestMap (j v)))
      (hEval : ∀ v, quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
          a₁ (f v) =
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
          a₁ (lowestMap (j v)))
      (hKer : ∀ v, Representations.linearMap (normalizingScalar⁻¹ • KS.operator t.val
        a₁ a₂ hStep) (f v) = 0) :
      ∀ v, quaternionicChamberEvaluation s m lam (F.exponentsAt t.val)
        a₁ (f v) = 0 := by
    let a := a₁
    let b := a₂
    let L := exchangeAmbientLieHom s m e
    intro v
    refine (Chamber.hExchangeLowestRangeReordering F t
      (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates
      a₁ a₂ lowestMap hLowestMap (V := V) e he ρ j hj v).elim fun w hw ↦ ?_
    have hr := Chamber.hExchangeCompactCoefficientUnique F t a e hadj ρ f (lowestMap.toLinearMap.comp j)
      hf hj hEval w
    have h0 := kernel_lowest_reordering F t KS δ L a b hStep
      (hExchangeAdjacentLocality e hadj he) normalizingScalar hLowestNormalized
      lowestMap (j w) (f w) hr (hKer w)
    let E := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
    exact (hEval v).trans ((congrArg (fun x ↦ E (lowestMap x)) hw.symm).trans h0)
  proof_checkpoint "exchange: let a := a₁"
  let a := a₁
  obtain ⟨e, f, hAdjacent, hExchangeTarget, hs₁, hperm, hregular⟩ :=
    Chamber.exchange_pair_scalar F σ hDetectingShiftCases t a₁ a₂ wallP wallQ hwall hIsEnd
  proof_checkpoint "exchange: have hsection :"
  have hsection : HasExchangeTensorSection lam σ (f.trans (Fin.castAddEmb m)) f
      (chamberTensorFrobeniusMap a kernelMap) detectingTensorAction := by
    refine Chamber.exchange_tensor_section (s := s) (m := m)
      detectingPositive detectingNegative hs lam σ detectingPositiveRow detectingNegativeRow
      hDetectingPositiveDegree hDetectingNegativeCast
      hDetectingPositiveHighest hDetectingNegativeHighest
      f (F.moving_degree (f 0) hs₁) (hMovingOneNegative hs₁)
      (chamberTensorFrobeniusMap a kernelMap)
      (fun j X v ↦ hChamberTensorLine a kernelMap (f j) X v) ?_
    exact (hChamberTensorHighest a kernelMap hKernelNonzero).elim fun w hw ↦
      ⟨w, hw.1, hw.2.1, hw.2.2 f⟩
  proof_checkpoint "exchange: refine hsection.elim"
  refine hsection.elim fun T hT ↦ hT.elim fun R hR ↦ hR.elim fun θ hθ ↦ ?_
  letI : AddCommGroup T := inferInstance
  letI : Module ℂ T := inferInstance
  letI : LieRing (Module.End ℂ T) := LieRing.ofAssociativeRing
  have hDom := hθ.1
  have hRows := hθ.2.1
  have hMinus := hθ.2.2.1
  have hHighestVector := hθ.2.2.2.1
  have hRaction := hθ.2.2.2.2.1
  have hRtop := hθ.2.2.2.2.2.1
  have hRirred := hθ.2.2.2.2.2.2.1
  have hRsection := hθ.2.2.2.2.2.2.2
  have hSmall : θ 1 ≤ 1 := by
    rcases hRows with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨π,hπ⟩ := hperm
  proof_checkpoint "exchange: let Rordered"
  let Rordered := R.comp (symplecticCoordinateLieEquiv π).symm.toLieHom
  let j : T →ₗ[ℂ] (chamberFamily t.val a).V :=
    kernelMap.toLinearMap.comp ((chamberUntwistedTensorVector a).comp T.subtype)
  have hJ (X : exchangeLie) (u : T) :
      (chamberFamily t.val a).action (exchangeAmbientLieHom s m e X.val) (j u) = j (Rordered X u) := by
    have h := hExchangeChamberTensorAction a e π kernelMap
      ((symplecticCoordinateLieEquiv π).symm X) u.val
    have hX := congrArg (fun Z : exchangeLie ↦ (chamberFamily t.val a).action
      (exchangeAmbientLieHom s m e Z.val) (j u)) ((symplecticCoordinateLieEquiv π).apply_symm_apply X)
    have hb := congrArg (fun b : Fin 2 ↪ Fin s ↦ detectingTensorAction
      (exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m))
        ((symplecticCoordinateLieEquiv π).symm X, 0),
       exchangePlaneLeviLieHom b ((symplecticCoordinateLieEquiv π).symm X, 0)) u.val) hπ
    have hval := hRaction ((symplecticCoordinateLieEquiv π).symm X) u
    exact hX.symm.trans (h.trans (congrArg (fun w ↦ kernelMap (chamberUntwistedTensorVector a w))
      (hb.trans hval.symm)))
  proof_checkpoint "exchange: have hProjectedFrobeniusSection"
  have hProjectedFrobeniusSection :
      let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
      let μ₀ : Weight 2 := fun j ↦ lam (f j)
      let W₂ := ⨂[ℂ] j : Fin 2, Sym[ℂ]^(μ₀ j) (ℂ × ℂ)
      letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
      letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
      letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
      letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
      letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
      letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
      ∃ (Φ : T →ₗ⁅ℂ,G⁆ W₂) (ψ : W₂ →ₗ⁅ℂ,G⁆ T), Φ ≠ 0 ∧
        (∀ u, Φ u = exchangeCoefficientPairProjection lam f
          (quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (j u))) ∧
        ∀ w, Φ (ψ w) = w := by
    intro G μ₀ W₂
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
    letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
    letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
    letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
    letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
    refine hRsection.elim fun Φ hΦ ↦ hΦ.elim fun ψ hψ ↦ ?_
    refine ⟨Φ, ψ, hψ.1, fun u ↦ ?_, hψ.2.2⟩
    exact (hψ.2.1 u).trans (congrArg (exchangeCoefficientPairProjection lam f)
      (hChamberTensorOriginalEvaluation a kernelMap u.val))
  have hJTop (u : T) :
      let z := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (j u)
      exchangeFibreCartan f z = ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ) • z := by
    intro z
    let b := ∑ k : ExchangePlaneComplement f, lam k.val
    have ht := hRtop u
    have hz : chamberTensorFrobeniusMap a kernelMap u.val = z :=
      hChamberTensorOriginalEvaluation a kernelMap u.val
    exact (congrArg (exchangeFibreCartan f) hz.symm).trans
      ((hExchangeFrobeniusCartan a kernelMap f u.val).symm.trans
        ((congrArg (chamberTensorFrobeniusMap a kernelMap) ht).trans
          ((map_smul (chamberTensorFrobeniusMap a kernelMap) (b : ℂ) u.val).trans
            (congrArg (fun v ↦ (b : ℂ) • v) hz))))
  have hJKernel (u : T) :
      Representations.linearMap (normalizingScalar⁻¹ • KS.operator t.val
        a₁ a₂ hStep) (j u) = 0 :=
    hNormalizedKernelPoint (chamberUntwistedTensorVector a u.val)
  let cT : ℂ := exchangeCasimir (θ 0 : ℝ) (θ 1 : ℝ)
  letI : Nontrivial T := ⟨⟨_, _, hHighestVector.choose_spec.1⟩⟩
  have hCasimir (u : T) : exchangeCasimirOfAction (T := T) R u = cT • u := by
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
    letI : LieModule.IsIrreducible ℂ exchangeLie T := hRirred
    obtain ⟨v, hv, hc, hE₀, hE₁⟩ := hHighestVector
    exact exchangeCompactCasimir_small_highest θ hDom hSmall v hv hc hE₀ hE₁ u
  proof_checkpoint "exchange: have hActualCasimir"
  have hActualCasimir := reordered_eigenvalue R π cT hCasimir
  letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T Rordered
  letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T Rordered
  let p₂ := exchangeNoncompact (Fin 2)
  proof_checkpoint "exchange: let x :="
  let x := quaternionicChamberExponents a (F.exponentsAt t.val)
  let «μ» := quaternionicChamberDegrees a lam
  let S := chamberFamily t.val a
  let Ev := quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
  let B := S.action.comp (exchangeAmbientLieHom s m e)
  let L := exchangeEvaluationTensor B j
  let A := normalizingScalar⁻¹ • KS.operator t.val a a₂
    hStep
  have hLKernel := exchangeEvaluationTensor_kernel B j (Representations.linearMap A)
    (fun Y v ↦ hNormalizedKernelStable (exchangeAmbientLieHom s m e Y) v) hJKernel
  have hLCompact := exchangeEvaluationTensor_compact B j hJ
  proof_checkpoint "exchange: have hReverseFormula"
  have hReverseFormula {U : Type} [AddCommGroup U] [Module ℂ U]
      [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
      (cU : ℂ) («ι» : U →ₗ⁅ℂ,exchangeLie⁆ (p₂ ⊗[ℂ] T))
      (hU : ∀ u : U, exchangeCompactCasimir u = cU • u) (u : U) :
      Ev (L («ι» u)) =
        ((x (e 0) : ℂ) - (x (e 1) : ℂ) + (cU - cT) / 2) •
          exchangeTraceCoefficient (Ev.comp j) («ι» u) := by
    exact evaluated_transition s m e hAdjacent «μ» x cT cU j
      (quaternionicChamberFibreCoordinates s m lam a).toLinearMap hJ hActualCasimir «ι» hU u
  let cBottom : ℂ :=
    exchangeCasimir (max («μ» (e 0)) («μ» (e 1)) : ℕ) (min («μ» (e 0)) («μ» (e 1)) : ℕ)
  let LowestLift {U : Type} [AddCommGroup U] [Module ℂ U]
      [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
      (g : U →ₗ[ℂ] S.V) : Prop :=
    ∃ j₀ : U →ₗ[ℂ] (Fin δ.dim → ℂ),
      (∀ (X : exchangeLie) (u : U), lowestMap (j₀ ⁅X, u⁆) =
        S.action (exchangeAmbientLieHom s m e X.val) (lowestMap (j₀ u))) ∧
      (∀ u, Ev (g u) = Ev (lowestMap (j₀ u)))
  proof_checkpoint "exchange: have hLiftKernel"
  have hLiftKernel {U : Type} [AddCommGroup U] [Module ℂ U]
      [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
      (g : U →ₗ[ℂ] S.V) (hg : ∀ (X : exchangeLie) (u : U),
        S.action (exchangeAmbientLieHom s m e X.val) (g u) = g ⁅X, u⁆)
      (hLowest : LowestLift g) (hKer : ∀ u, Representations.linearMap A (g u) = 0) :
      ∀ u, Ev (g u) = 0 := by
    refine Exists.elim hLowest fun j₀ h₀ ↦ ?_
    exact hExchangeKernelEvaluationOnLowest e hAdjacent hExchangeTarget
      (LieModule.toEnd ℂ exchangeLie U) g j₀ (fun X u ↦ (hg X u).symm)
      h₀.1 h₀.2 hKer
  let project := exchangeCoefficientPairProjection lam f
  let IsTop (z : ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
    exchangeFibreCartan f z = ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ) • z
  let ProjectedLowestLift {U : Type} [AddCommGroup U] [Module ℂ U]
      [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
      (g : U →ₗ[ℂ] S.V) : Prop :=
    ∃ j₀ : U →ₗ[ℂ] (Fin δ.dim → ℂ),
      (∀ (X : exchangeLie) (u : U), lowestMap (j₀ ⁅X, u⁆) =
        S.action (exchangeAmbientLieHom s m e X.val) (lowestMap (j₀ u))) ∧
      (∀ u, IsTop (Ev (lowestMap (j₀ u)))) ∧
      (∀ u, project (Ev (g u)) = project (Ev (lowestMap (j₀ u))))
  proof_checkpoint "exchange: have hLowestLiftOfProjection"
  have hLowestLiftOfProjection {U : Type} [AddCommGroup U] [Module ℂ U]
      [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
      (g : U →ₗ[ℂ] S.V) (htop : ∀ u, IsTop (Ev (g u)))
      (hLift : ProjectedLowestLift g) : LowestLift g := by
    refine Exists.elim hLift fun j₀ h₀ ↦ ?_
    exact ⟨j₀, h₀.1, fun u ↦ hExchangeFibreProjectionInjective f (htop u)
      (h₀.2.1 u) (h₀.2.2 u)⟩
  let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let ν : Weight 2 := fun k ↦ lam (f k)
  let W₂ := ⨂[ℂ] k : Fin 2, Sym[ℂ]^(ν k) (ℂ × ℂ)
  letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
  letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
  let V₀ := Fin lowestNegativeType.dim → ℂ
  let d₀ := quaternionicCompactMatrixLieHom s lowestNegativeType.action
  let inc₀ := (exchangePlaneLeviLieHom f).comp
    (LieHom.inl ℂ exchangeLie (LieAlgebra.Symplectic.sp (ExchangePlaneComplement f) ℂ))
  let d := d₀.comp inc₀
  letI : LieRingModule exchangeLie V₀ := LieRingModule.compLieHom V₀ d
  letI : LieModule ℂ exchangeLie V₀ := LieModule.compLieHom V₀ d
  let F₀ := lowestUntwistedFrobenius a lowestMap
  have hComplementDiagonal : exchangePlaneComplementTotal f =
      ∑ k : ExchangePlaneComplement f, (minusculeDiagonal (Pi.single k.val (1 : ℂ))).val := by
    have h := congrArg
      (LinearMap.snd ℂ (LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin s) ℂ)) (hExchangeComplementCartanSum f)
    simpa only [map_add, map_sum, LinearMap.snd_apply, Finset.sum_const_zero, add_zero] using h
  proof_checkpoint "exchange: have hActualLowestComparison"
  have hActualLowestComparison
      {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
      [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
      [LieModule.IsIrreducible ℂ exchangeLie U]
      (v : U) (hv : v ≠ 0)
      (hH : ∀ x y : ℂ, ⁅exchangeH x y, v⁆ =
        ((max (ν 0) (ν 1) : ℕ) * (x : ℂ) + (min (ν 0) (ν 1) : ℕ) * (y : ℂ)) • v)
      (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0) :
      letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
      letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
      ∀ Φ : U →ₗ⁅ℂ,G⁆ W₂, Φ ≠ 0 →
        ∃ K : U →ₗ⁅ℂ,exchangeLie⁆ V₀,
          (∀ u, IsTop (F₀ (K u))) ∧ (∀ u, Φ u = project (F₀ (K u))) := by
    exact exchangeLowestCoefficient_lift n lam f lowestNegativeType F₀
      (hLowestUntwistedFrobeniusLineDifferential a lowestMap)
      hComplementDiagonal (hExchangeLowestFrame f) v hv hH hE₀ hE₁
  -- The same comparison transports both the bottom row and the
  -- return from an additional row to the prescribed chamber.
  proof_checkpoint "exchange: have hOrderedLowestLift"
  have hOrderedLowestLift
      {U : Type} [AddCommGroup U] [Module ℂ U]
      [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
      (K : U →ₗ⁅ℂ,exchangeLie⁆ V₀) (g : U →ₗ[ℂ] S.V)
      (hKTop : ∀ u, IsTop (F₀ (K u)))
      (hKProj : ∀ u, project (Ev (g u)) = project (F₀ (K u))) :
      let D := (LieModule.toEnd ℂ exchangeLie U).comp (symplecticCoordinateLieEquiv π).symm.toLieHom
      letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U D
      letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U D
      ProjectedLowestLift g := by
    let K₀ := K.toLinearMap
    have hKLie (X : exchangeLie) (u : U) := K.map_lie X u
    intro D
    letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U D
    letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U D
    refine ⟨(chamberLowestVector a).comp K₀, ?_, hKTop, hKProj⟩
    intro X u
    change lowestMap (chamberLowestVector a (K₀ (D X u))) =
      S.action (exchangeAmbientLieHom s m e X.val) (lowestMap (chamberLowestVector a (K₀ u)))
    have h := hExchangeChamberLowestAction a e π lowestMap
      ((symplecticCoordinateLieEquiv π).symm X) (K₀ u)
    have hX := congrArg (fun Z : exchangeLie ↦ S.action (exchangeAmbientLieHom s m e Z.val)
      (lowestMap (chamberLowestVector a (K₀ u)))) ((symplecticCoordinateLieEquiv π).apply_symm_apply X)
    have hb := congrArg (fun b : Fin 2 ↪ Fin s ↦
      quaternionicCompactMatrixAction s lowestNegativeType.action (exchangePlaneLeviLieHom b
        ((symplecticCoordinateLieEquiv π).symm X, 0)) (K₀ u)) hπ
    exact (congrArg (fun z ↦ lowestMap (chamberLowestVector a z))
      ((hKLie ((symplecticCoordinateLieEquiv π).symm X) u).trans hb.symm)).trans
        (h.symm.trans hX)
  let ρ := fun X : exchangeLie ↦ S.action (exchangeAmbientLieHom s m e X.val)
  let K := fun y : S.V ↦ Representations.linearMap A y = 0
  proof_checkpoint "exchange: have hvan"
  have hvan : BottomCoefficientVanishes ν π ρ K Ev project (exchangeFibreCartan f)
      ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ) := by
    intro U hAdd hMod hFinite hRing hLie hIrredU v hv hH hA hB
    letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
    letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
    intro Φ hΦ g hproj hg htop hker
    refine (hActualLowestComparison v hv hH hA hB Φ hΦ).elim fun K₀ hcmp ↦ ?_
    have hlift := hOrderedLowestLift K₀ g hcmp.1 (fun y ↦ (hproj y).symm.trans (hcmp.2 y))
    let D := (LieModule.toEnd ℂ exchangeLie U).comp (symplecticCoordinateLieEquiv π).symm.toLieHom
    letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U D
    letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U D
    exact hLiftKernel g hg (hLowestLiftOfProjection g htop hlift) hker
  let scalar := (x (e 0) : ℂ) - (x (e 1) : ℂ) + (cBottom - cT) / 2
  proof_checkpoint "exchange: have hshape"
  have hshape (hNot : ¬(θ 0 = max (ν 0) (ν 1) ∧ θ 1 = min (ν 0) (ν 1))) :
      ν 0 ≤ 1 ∧ ν 0 ≤ ν 1 ∧ θ 0 = ν 1 + 1 ∧ θ 1 = 1 - ν 0 ∧
      cBottom = (exchangeCasimir (ν 1 : ℝ) (ν 0 : ℝ) : ℂ) ∧ scalar ≠ 0 := by
    have hShape : ν 0 ≤ 1 ∧ ν 0 ≤ ν 1 ∧ θ 0 = ν 1 + 1 ∧ θ 1 = 1 - ν 0 := by
      dsimp only [ν] at hNot ⊢
      rcases hRows with ⟨hk₀, h⟩ | ⟨hk₀, h⟩ <;> rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    obtain ⟨hk, hkl, hθ₀, hθ₁⟩ := hShape
    have hDegree (r : Fin 2) : «μ» (e (π r)) = ν r := by
      change lam (((π.toEmbedding.trans e).trans a.1.symm.toEmbedding) r) = lam (f r)
      rw [hπ]
    have hBottom : cBottom = (exchangeCasimir (ν 1 : ℝ) (ν 0 : ℝ) : ℂ) := by
      have h₀ := hDegree 0
      have h₁ := hDegree 1
      unfold cBottom
      rcases exchangePlanePerm_cases π with h | h
      · simp only [h, Equiv.refl_apply] at h₀ h₁
        rw [h₀, h₁, max_eq_right hkl, min_eq_left hkl]
      · simp only [h, Equiv.swap_apply_left, Equiv.swap_apply_right] at h₀ h₁
        rw [h₀, h₁, max_eq_left hkl, min_eq_right hkl]
    exact ⟨hk, hkl, hθ₀, hθ₁, hBottom, hregular θ hDom hRows hMinus hNot⟩
  letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
  letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
  letI : LieModule.IsIrreducible ℂ exchangeLie T := hRirred
  proof_checkpoint "exchange: exact exchange_no_kernel"
  exact exchange_no_kernel ν π ρ K Ev project (exchangeFibreCartan f)
    ((∑ k : ExchangePlaneComplement f, lam k.val : ℕ) : ℂ) hvan
    (T := T) θ j L scalar cBottom hshape hHighestVector hJ hJTop hJKernel
    hProjectedFrobeniusSection hLKernel hLCompact (fun J hU ↦ hReverseFormula cBottom J hU)

end ClassicalFPP.SectionFive
