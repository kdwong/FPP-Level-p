import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialEndCompactMultiplicity
import ClassicalFPP.SectionFourTrivialPrescribedWallCommonEvaluation
import ClassicalFPP.SectionFourTrivialEndLowestNormalization
import ClassicalFPP.SectionFourTrivialEndResidualColumn
import ClassicalFPP.SectionFourTrivialPrescribedWallPointLift
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationSeparation
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationCovariance
import ClassicalFPP.SectionFourTrivialPrescribedWallInjectivity
import ClassicalFPP.SectionFourTrivialPrescribedEndEvaluations
import ClassicalFPP.SectionFourTrivialPrescribedEndTarget
import ClassicalFPP.SectionFourTrivialEndReflectionCoefficient
import ClassicalFPP.SectionFourTrivialEndReflectionPoints
import ClassicalFPP.SectionFourTrivialPrescribedWallConstituents
import ClassicalFPP.SectionFourTrivialEndPointCovariance
import ClassicalFPP.SectionFourTrivialEndTensorComparison

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false

open CategoryTheory Matrix Representation WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SplitSymplecticEnd
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage
  prescribedComplementaryStandardModule prescribedComplementaryNativeEvaluation

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation prescribedWallRestrictionMap


private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "C" => compactSymplecticCoordinateAlgebra r
local notation "B" x => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "W" x => originalNativeCompactWeight r (fun i ↦ ((x i : ℤ) : ℂ))
local notation "Ax" => Fin r ⊕ Fin r
local notation "grade" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "κ" => complexPointHom C

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x E).card

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (n + 1) ⊕ Fin (n + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : Lemma47SplitBlock R j b → ℂ) (v : ℂ) (q : Fin b)

local notation "y" => s.descendingWall i
local notation "a" => s.descendingFlag i.castSucc
local notation "t'" => plateauTrivialLineParameters S t v
local notation "Jend" => (Sum.inr (Sum.inr q) : J)
local notation "I₁" => Fin (m + 1)
local notation "i₀" => Fin.last m
local notation "P" => lemma47SplitLeviPair y
local notation "P₀" => lemma47SplitLeviPair x
local notation "K" => WithConv ((B y) →ₐ[ℂ] ℂ)
local notation "K₀" => WithConv ((B x) →ₐ[ℂ] ℂ)
local notation "C₁" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (m + 1)
local notation "K₁" => WithConv (C₁ →ₐ[ℂ] ℂ)
local notation "f" => prescribedEndFrame e q
local notation "ea" => prescribedEndActiveEquiv e q
local notation "L" => ComplementaryRootSignature.endBlockMap Jend
local notation "lab" => (L ∘ lemma47ProductBlockLabel (n := n) e)
local notation "axes" => blockAxesOfEquiv lab none (ea).symm
local notation:max "V" Z:arg side:arg =>
  prescribedWallRelativeStandardModule (n := r) (m := m) (R := R) (j := j) (b := b)
    e d hd he S s href Z i side t v
local notation:max "ev" Z:arg side:arg => prescribedWallRelativeEvaluation e d hd he S s href Z i side t v
local notation:max "X" Z:arg side:arg =>
  prescribedComplementaryStandardModule (n := r) (m := m) (R := R) (j := j) (b := b)
    e d hd he S s href Z t v (.some (complementaryFineIndex e d S i side))
local notation:max "Rmap" Z:arg side:arg => prescribedWallRestrictionMap e d hd he S s href Z i side t v
local notation "ρ" c => pointRepresentation c
local notation:max "θ" A:arg side:arg => ρ (endNativeCompactType A side)
local notation:max "Γ" M₀:arg φ:arg => (M₀).action.comp φ

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 2600 in
set_option cleanup.letToHave false in
/-- Injectivity at the actual prescribed symplectic end wall. The
relative operator is assumed to satisfy restriction and normalization
on the lowest end type. -/
theorem prescribedEndWall_adjacent_injective
    (hcross : ∀ u z : Ax, (grade a u < grade a z ∧ grade y u = grade y z) ↔
      (ComplementaryRootSignature.end Jend).Crosses (prescribedWallLabel e u) (prescribedWallLabel e z))
    (hx : (m : ℝ) + 1 < (t' Jend).re)
    (k : Fin R → ℕ) (hk : ∀ j, 0 < k j)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (u₀ : H.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ M : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction M u₀ = ((m + 1 : ℕ) * M.trace) • u₀)
    (hlower : ∀ M : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower M)) u₀ = 0)
    (δ τ : CompactType C) (μ ν : Fin r → ℤ)
    (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ Fin r)
    (hμ : ∀ j, μ j = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm j))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ j, ν j ≤ ((m + 1 : ℕ) : ℤ) + 1)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ (W μ))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ (W ν))
    (hocc : τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare r))) :
    let Z := lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (A : @Quiver.Hom (Representations.{0} (originalSymplecticCartanPair r).pairCoordinates)
        inferInstance (X Z false) (X Z true))
      (T : @Quiver.Hom (Representations.{0} P) inferInstance (V Z false) (V Z true)),
      (∀ u : (X Z false).V,
        Rmap Z true (Representations.linearMap A u) = Representations.linearMap T (Rmap Z false u)) →
      PrescribedEndLowestNormalization e d hd he S s href i t v q Z (m + 1) T →
      Function.Injective (Representations.compactMultiplicityMap κ ((ρ τ.action).comp κ) A) := by
  classical
  intro Z A T hKS hnorm
  let aNorm := m + 1
  let iKS := restrictMorphismToAllPoints («X» := V Z false) (Y := V Z true) T
  let π₀ := ρ (V Z false).coaction
  let π₁ := ρ (V Z true).coaction
  have habs := prescribedWall_abs_eq_iff_endBlockMap e d S hd he s href i Jend hcross
  let hEvaluations := prescribedEndWall_relativeEvaluations (n := r) (m := m) (R := R)
    (j := j) (b := b) e d hd he S s href i t v q hcross aNorm k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
  let hzero := Classical.choose hEvaluations
  have hP := Classical.choose_spec hEvaluations
  have hActiveFrame (u : I₁) : axes (.inl u) = f (.inl u) := by
    change ((ea).symm.symm u).val = f (.inl u)
    rfl
  have hzFrame (u : I₁) : y (f (.inl u)) = 0 := by
    have h := hzero false (.inl u)
    simpa [prescribedEndSign, exchangeSignedAxes, OrdinaryInduction.splitDiagonalWeights,
      endBlockAxes, Equiv.sumSumSumComm] using h
  have hz (u : I₁) : y (axes (.inl u)) = 0 :=
    (congrArg y (hActiveFrame u)).trans (hzFrame u)
  have hU (u : {k : Fin r // k ∉ Set.range (prescribedEndAxes e q)}) :
      y (f (.inr u)) ≠ 0 := by
    intro h
    change y u.val = 0 at h
    have hEq := (habs u.val (axes (.inl 0))).1 (by rw [h, hz 0])
    have hu : lab u.val = none := hEq.trans (ea 0).property
    obtain ⟨index, hIndex⟩ := (ea).surjective ⟨u.val, hu⟩
    exact u.property ⟨index, congrArg Subtype.val hIndex⟩
  let coord := exists_endWallCompactBlockCoordinate axes y hz
  let c := Classical.choose coord
  have hc := Classical.choose_spec coord
  have hCoordFrame : lemma47NativeBlockCoordinate axes = lemma47NativeBlockCoordinate f :=
    endNativeBlockCoordinate_eq_of_zeroExtensions axes f
      (matrixBlock_activeTensor_frame_eq lab none ea f hActiveFrame)
  have hcFrame : c.comp (lemma47SplitCompactComplexRestriction y) =
      lemma47NativeBlockCoordinate f := hc.trans hCoordFrame
  let jEnd : K₁ →* K := BialgHom.mapDomain c
  let fineRestriction : (B y) →ₐc[ℂ] (B x) :=
    (prescribedWallOriginalCompactRestriction (n := r) (m := m) (R := R) (j := j) (b := b)
      e d hd he S s href Z i false)
  let σ₀ : K₀ →* K := BialgHom.mapDomain fineRestriction
  refine prescribedWall_adjacent_injective e d hd he S s href Z i t v L
    (fun u z h ↦ (habs u z).1 h) τ A T hKS ?_
  intro θWall f₀ E₀ hf₀ hE₀ g D hD F hF hE hdetect
  have hDetectedInFrame :
      ∃ z ∈ D.toSubmodule,
        F ((ρ τ.action) (lemma47NativePointOfMatrix r (lemma47CompactIsotropicFrame e)) z) ≠ 0 := by
    obtain ⟨z, hz, hzEval⟩ := hdetect
    exact ⟨z, hz, fun h ↦ hzEval ((hE z).trans h)⟩
  obtain ⟨raised,ω,⟨U₀⟩⟩ := prescribedEndWall_contributing_tensor_fixedFrame e d hd he
    aNorm (by omega) k hk H hH u₀ hu₀ hscalar hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ
    hocc q D hD F hDetectedInFrame hF
  let p₀ := (matrixBlockPoints_activeEquiv lab none).toMonoidHom.comp f₀
  let G₀ : K →* Matrix.GeneralLinearGroup I₁ ℂ := ((Units.map (Matrix.reindexAlgEquiv ℂ ℂ (ea).symm).toMonoidHom).comp
    ((MonoidHom.fst _ _).comp p₀))
  let G : K → Matrix I₁ I₁ ℂ := fun p ↦ (G₀ p).val
  let G' : K → Matrix I₁ I₁ ℂ := fun p ↦ ((G₀ p)⁻¹).val
  let η : Representation ℂ K ω := ω.ρ.comp ((MonoidHom.snd _ _).comp p₀)
  let activePoint : K →* K₁ := (lemma47NativePointOfMatrixHom (m + 1)).comp G₀
  let θ₀ : Representation ℂ K (I₁ → ℂ) := (θ aNorm false).comp activePoint
  let θ₁ : Representation ℂ K (I₁ → ℂ) := (θ aNorm true).comp activePoint
  have hG (p : K) : G p = endWallActiveMatrix f y p :=
    prescribedEndActivePoint_native e q y f₀ hf₀ p
  have hver (p : K₁) : G₀ (jEnd p) = (originalNativeSymplecticMatrixCoordinates (m + 1)).points p ∧
      η (jEnd p) = 1 := by
    have h := prescribedEndActivePoint_insert e q y f₀ hf₀ c hc p
    change f₀ (jEnd p) = _ at h
    constructor
    · change Units.map (Matrix.reindexAlgEquiv ℂ ℂ (ea).symm).toMonoidHom (f₀ (jEnd p) none) = _
      rw [h,Pi.mulSingle_eq_same]
      apply Units.ext
      exact (Matrix.reindexAlgEquiv ℂ ℂ ea).symm_apply_apply _
    · have he : ((MonoidHom.snd _ _).comp p₀) (jEnd p) = 1 := by
        funext l
        change (f₀ (jEnd p)) l.val = 1
        rw [h,Pi.mulSingle_eq_of_ne l.property]
      change ω.ρ (((MonoidHom.snd _ _).comp p₀) (jEnd p)) = 1
      rw [he,map_one]
  have hSection (p : K₁) : activePoint (jEnd p) = p := by
    change lemma47NativePointOfMatrix (m + 1) (G₀ (jEnd p)) = p
    rw [(hver p).1]
    exact lemma47NativePoint_injective (m + 1) (lemma47NativePointOfMatrix_apply (m + 1) _)
  have hθ (b : Bool) (p : K₁) (u : I₁ → ℂ) :
      (if b then θ₁ else θ₀) (jEnd p) u = θ aNorm b p u := by
    cases b <;> change θ aNorm _ (activePoint (jEnd p)) u = _ <;> rw [hSection]
  have hN (L₀ : (θ₀.tprod η).IntertwiningMap π₀) : (ev Z true).comp (iKS.comp L₀).toLinearMap =
      (ev Z false).comp L₀.toLinearMap := by
    apply TensorProduct.ext'
    intro u w
    let L₁ : (θ aNorm false).IntertwiningMap (π₀.comp jEnd) :=
      ⟨L₀.toLinearMap.comp ((TensorProduct.mk ℂ _ _).flip w),fun p ↦ LinearMap.ext fun z ↦ by
        have hFixed : η (jEnd p) w = w :=
          (congrArg (fun endo : Module.End ℂ ω ↦ endo w) (hver p).2).trans (Module.End.one_apply w)
        have hTensor : θ₀ (jEnd p) z ⊗ₜ[ℂ] η (jEnd p) w = θ aNorm false p z ⊗ₜ[ℂ] w :=
          congrArg₂ (fun z₁ : I₁ → ℂ ↦ fun z₂ : ω ↦ z₁ ⊗ₜ[ℂ] z₂) (hθ false p z) hFixed
        exact (congrArg (fun z₀ ↦ L₀ z₀) hTensor.symm).trans
          (L₀.isIntertwining _ _ (jEnd p) (z ⊗ₜ[ℂ] w))⟩
    exact hnorm c hc L₁ u
  obtain ⟨u, hu, hEval⟩ := hdetect
  let eSource : (V Z false).V →ₗ[ℂ] Z.V := ev Z false
  have hNonzero : g u ≠ 0 := by
    intro h
    exact hEval ((congrArg eSource h).trans eSource.map_zero)
  have hFromMultiplicity {W' : Type} [AddCommGroup W'] [Module ℂ W']
      (σ : Representation ℂ K W') (equiv : σ.Equiv (D.toRepresentation.comp f₀))
      (h : Function.Injective (IntertwiningMap.llcomp σ π₀ π₁ iKS)) :
      ∃ z ∈ D.toSubmodule, Representations.linearMap T (g z) ≠ 0 := by
    let gPoint : Representation.IntertwiningMap (θWall.comp f₀) π₀ :=
      ⟨g.toLinearMap, fun p ↦ LinearMap.ext fun z ↦ g.isIntertwining _ _ p z⟩
    let inc : Representation.IntertwiningMap (D.toRepresentation.comp f₀) (θWall.comp f₀) :=
      ⟨D.toSubmodule.subtype, fun _ ↦ rfl⟩
    let lift : σ.IntertwiningMap π₀ := gPoint.comp (inc.comp equiv.toIntertwiningMap)
    by_contra hZero
    have hComp : IntertwiningMap.llcomp σ π₀ π₁ iKS lift = 0 := by
      ext v
      have hv : (equiv v).val ∈ D.toSubmodule := (equiv v).property
      have hT : Representations.linearMap T (g (equiv v).val) = 0 := by
        by_contra hT
        exact hZero ⟨(equiv v).val, hv, hT⟩
      change iKS (g (equiv v).val) = 0
      exact (pointMorphism_apply_eq_linearMap («X» := V Z false) (Y := V Z true)
        T (g (equiv v).val)).trans hT
    have hLift : lift = 0 := (injective_iff_map_eq_zero _).mp h lift hComp
    obtain ⟨v, hv⟩ := equiv.toLinearEquiv.surjective ⟨u, hu⟩
    have hv' : (equiv v).val = u := congrArg Subtype.val hv
    have hz := DFunLike.congr_fun hLift v
    change g (equiv v).val = 0 at hz
    exact hNonzero ((congrArg (fun w ↦ g w) hv').symm.trans hz)
  cases raised
  · let E' : (θ₀.tprod η).Equiv (D.toRepresentation.comp f₀) :=
      Representation.Equiv.mk U₀.toLinearEquiv (fun p ↦ U₀.toIntertwiningMap.isIntertwining' (f₀ p))
    have hLowest : Function.Injective (IntertwiningMap.llcomp (θ₀.tprod η) π₀ π₁ iKS) :=
      normalizedMultiplicity_injective (θ₀.tprod η) π₀ π₁ iKS (ev Z false) (ev Z true)
        (prescribedWall_relativeEvaluation_separates e d hd he S s href Z i false t v) hN
    exact hFromMultiplicity (θ₀.tprod η) E' hLowest
  · let E' : (θ₁.tprod η).Equiv (D.toRepresentation.comp f₀) :=
      Representation.Equiv.mk U₀.toLinearEquiv (fun p ↦ U₀.toIntertwiningMap.isIntertwining' (f₀ p))
    have hNoSign : prescribedEndSign e q false = (fun _ : Fin r ↦ false) := by
      funext axis
      simp [prescribedEndSign]
    have hZeroNative := hzero false
    rw [hNoSign] at hZeroNative
    obtain ⟨cSym,hSym⟩ := exists_endWall_upper_coaction f y hZeroNative hU
    let α := ρ cSym
    have hSource (p : K) (u : I₁ → ℂ) : θ₀ p u = (G p).det ^ aNorm • ((G' p).transpose *ᵥ u) := by
      change atPoint (lemma47NativePointOfMatrix (m + 1) (G₀ p)).ofConv
        (endNativeCompactType aNorm false) u = _
      rw [endNativeCompactType_atPoint, lemma47NativePointOfMatrix_apply] <;> rfl
    have hTarget (p : K) (u : I₁ → ℂ) : θ₁ p u = (G p).det ^ aNorm • (G p *ᵥ u) := by
      change atPoint (lemma47NativePointOfMatrix (m + 1) (G₀ p)).ofConv
        (endNativeCompactType aNorm true) u = _
      rw [endNativeCompactType_atPoint, lemma47NativePointOfMatrix_apply] <;> rfl
    have hα (p : K) (u : symmetricMatrices I₁) : α p u = symmetricCongruence (G p) u := by
      rw [hG]
      exact hSym p u
    have hInverse (p : K) : G p * G' p = 1 := (G₀ p).mul_inv
    have hLower : θ₀ = (θ aNorm false).comp activePoint := rfl
    have hContraction := @endNativeTensorQuotient_of_section m K AlgHom.convGroup
      aNorm activePoint jEnd hSection θ₀ θ₁ hLower α G G' hInverse
    obtain ⟨F₀,hF₀⟩ := hContraction hSource hTarget hα
    let inc : Representation.IntertwiningMap (D.toRepresentation.comp f₀)
        ((matrixBlockPointRepresentation lab τ.action).comp f₀) :=
      ⟨D.toSubmodule.subtype,fun _ ↦ rfl⟩
    let emb : (θ₁.tprod η).IntertwiningMap
        ((ρ τ.action).comp (BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y))) :=
      E₀.toIntertwiningMap.comp (inc.comp E'.toIntertwiningMap)
    let i₀' : (θ₁.tprod η).IntertwiningMap
        (ρ (corestrictRationalComodule (lemma47SplitCompactComplexRestriction y).toCoalgHom τ.action)) :=
      ⟨emb.toLinearMap,fun p ↦ LinearMap.ext fun z ↦ by
        have hi := emb.isIntertwining _ _ p z
        change emb ((θ₁.tprod η) p z) = atPoint
          (p.ofConv.comp (lemma47SplitCompactComplexRestriction y).toAlgHom) τ.action (emb z) at hi
        rw [← pairCoordinate_corestrict_atPoint] at hi
        exact hi⟩
    have hi₀' : Function.Injective i₀' := by
      intro u v h
      change E₀ (E' u).val = E₀ (E' v).val at h
      exact E'.toLinearEquiv.injective (Subtype.ext (E₀.toLinearEquiv.injective h))
    obtain ⟨c₀,hc₀⟩ := exists_lowerTensor_coaction (lemma47WallCompactAlgebraicPointsSeparate y)
      cSym _ θ₀ θ₁ η i₀' hi₀' F₀ hF₀
    let j₀ := endWallLeviLie f (prescribedEndSign e q false) y (hzero false)
    have hNativeLie (sign₀ : Fin r → Bool) (hSign : sign₀ = fun _ ↦ false)
        (hGrade : ∀ u : I₁ ⊕ I₁, grade y (exchangeSignedAxes sign₀ (endBlockAxes f (.inl u))) = 0) :
        endWallLeviLie f sign₀ y hGrade = endWallLeviLie f (fun _ ↦ false) y hZeroNative := by
      subst sign₀
      rfl
    have hj₀ : j₀ = endWallLeviLie f (fun _ ↦ false) y hZeroNative :=
      hNativeLie _ hNoSign (hzero false)
    let j₁ := endWallLeviLie f (prescribedEndSign e q true) y (hzero true)
    let coeff := Z.action.comp (endWall_residualFactorLie i₀ e d (prescribedEndResidualAxes m))
    -- The fine reflection, the residual turn and the normalized evaluations
    -- enter the two end transition identities below.
    have hK (side : Bool) (L₀ : (θ₀.tprod η).IntertwiningMap (ρ (V Z side).coaction))
        (M : Matrix I₁ I₁ ℂ) (u : I₁ → ℂ) (w : ω) :
        (V Z side).action (j₀ ⟨compactBlock M,compactBlock_mem_symplectic M⟩)
          (L₀ (u ⊗ₜ[ℂ] w)) = L₀ (determinantDualAction (aNorm : ℂ) M u ⊗ₜ[ℂ] w) := by
      let Y := originalCompactTangentEquiv (m + 1) ((originalNativeCompactLieEquiv (m + 1)).symm M)
      have hSpectator (p : C₁ →ₐ[ℂ] ℂ) (w : ω) : η (toConv (p.comp c.toAlgHom)) w = w := by
        change η (jEnd (toConv p)) w = w
        rw [(hver (toConv p)).2, Module.End.one_apply]
      have hh := compactTensorMap_restricted_differential («B» := B y) («C» := C₁) c
        (compactCoordinateAlgebraicPointsSeparate (m + 1)) (endNativeCompactType aNorm false)
        (V Z side).coaction θ₀ η (fun p u ↦ hθ false (toConv p) u)
        hSpectator L₀ Y u w
      have hTan : (lemma47SplitLeviPair y).inclusion (coordinateTangentMap c Y) =
          endWallLeviLie f (fun _ ↦ false) y hZeroNative ⟨compactBlock M, compactBlock_mem_symplectic M⟩ :=
        endWallCompactBlockCoordinate_tangent f y c hcFrame hZeroNative M
      rw [← hj₀] at hTan
      have hDiff := LinearMap.congr_fun ((V Z side).differential (coordinateTangentMap c Y))
        (L₀ (u ⊗ₜ[ℂ] w))
      rw [hTan] at hDiff
      have hWeight : originalCompactMatrixAction (m + 1) (endNativeCompactType aNorm false) M u =
          determinantDualAction (aNorm : ℂ) M u := by
        rw [endNativeCompactType_action] <;> rfl
      exact hDiff.trans (hh.trans (congrArg (fun z : I₁ → ℂ ↦ L₀ (z ⊗ₜ[ℂ] w)) hWeight))
    have hΓ (p : K) (B₀ : symmetricMatrices I₁) (u : (V Z false).V) :
        π₀ p ((Γ (V Z false) j₀) (upperRightSymmetricLieMap B₀) u) =
          (Γ (V Z false) j₀) (upperRightSymmetricLieMap (symmetricCongruence (G p) B₀)) (π₀ p u) := by
      rw [hG p, hj₀]
      exact endWall_upper_compactCovariance f y hZeroNative hU (V Z false) p B₀ u
    have hNativeFine (p : K₀) : lemma47SignedWallNativePoint y (σ₀ p) =
        lemma47SignedWallNativePoint x p := by
      have h := prescribedWallOriginalCompactRestriction_ambient e d hd he S s href Z i false
      have hp : (p.ofConv.comp fineRestriction.toAlgHom).comp
          (lemma47SplitCompactComplexRestriction y).toAlgHom =
          p.ofConv.comp (lemma47SplitCompactComplexRestriction x).toAlgHom := by
        rw [AlgHom.comp_assoc, ← BialgHom.comp_toAlgHom]
        exact congrArg (fun ψ : (ℂ ⊗[ℝ] C) →ₐc[ℂ] (B x) ↦ p.ofConv.comp ψ.toAlgHom) h
      exact congrArg (fun ψ : (ℂ ⊗[ℝ] C) →ₐ[ℂ] ℂ ↦
        (originalNativeSymplecticMatrixCoordinates r).points (toConv ψ)) hp
    have hComp (p : K₀) (u : I₁ → ℂ) : (θ₀ (σ₀ p) u) i₀ = (θ₁ (σ₀ p) u) i₀ := by
      have h := prescribedEndFineCompact_axis e d hd he q p.ofConv
      have hM : G (σ₀ p) = (lemma47SignedWallNativePoint x p).val.submatrix
          (prescribedEndAxes e q) (prescribedEndAxes e q) := by
        rw [hG, endWallActiveMatrix, hNativeFine] <;> rfl
      refine endNativeCompactType_axis_same aNorm i₀ (G₀ (σ₀ p)) ?_ ?_ ?_ u
      · change ∀ j, j ≠ i₀ → G (σ₀ p) i₀ j = 0
        rw [hM]
        exact h.1
      · change ∀ j, j ≠ i₀ → G (σ₀ p) j i₀ = 0
        rw [hM]
        exact h.2.1
      · change G (σ₀ p) i₀ i₀ * G (σ₀ p) i₀ i₀ = 1
        rw [hM]
        exact h.2.2
    let pℓ : K₀ := toConv (prescribedEndReflection e d hd he q)
    have hℓNative : (lemma47SignedWallNativePoint y (σ₀ pℓ)).val =
        Matrix.diagonal (fun j : Fin r ↦ if j = e (.inr ⟨.inr (.inr q), 0⟩) then -1 else 1) :=
      (congrArg Units.val (hNativeFine pℓ)).trans (prescribedEndReflection_native e d hd he q)
    have hℓ : G (σ₀ pℓ) = Matrix.diagonal (fun i : I₁ ↦ if i = i₀ then -1 else 1) := by
      rw [hG,endWallActiveMatrix,hℓNative,← prescribedEndFrame_line e q]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Function.comp_apply,
        (f).injective.eq_iff, Sum.inl.injEq]
    have hInsert {p : K} (u : Matrix.GeneralLinearGroup I₁ ℂ)
        (hu : (lemma47SignedWallNativePoint y p).val.submatrix axes axes =
          Matrix.fromBlocks u.val 0 0
            (1 : Matrix {k : Fin r // lab k ≠ none} {k : Fin r // lab k ≠ none} ℂ)) :
        η p = 1 := by
      let z := lemma47NativePointOfMatrix (m + 1) u
      have hz' := lemma47NativeBlockCoordinate_atPoint axes z
      have he : BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y) (jEnd z) =
          toConv (z.ofConv.comp (lemma47NativeBlockCoordinate axes).toAlgHom) := by
        change toConv (z.ofConv.comp (c.comp (lemma47SplitCompactComplexRestriction y)).toAlgHom) = _
        rw [hc]
      have hp : BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y) p =
          BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y) (jEnd z) := by
        apply lemma47NativePoint_injective r
        apply Units.ext
        apply (Matrix.reindexAlgEquiv ℂ ℂ axes).symm.injective
        rw [he]
        change (lemma47SignedWallNativePoint y p).val.submatrix axes axes =
          ((originalNativeSymplecticMatrixCoordinates r).points
            (toConv (z.ofConv.comp (lemma47NativeBlockCoordinate axes).toAlgHom))).val.submatrix axes axes
        have hZ : (originalNativeSymplecticMatrixCoordinates (m + 1)).points z = u :=
          lemma47NativePointOfMatrix_apply (m + 1) u
        rw [hz', hZ]
        exact hu
      have hmatch : p = jEnd z := by
        apply WithConv.ofConv_injective
        apply AlgHom.ext
        intro coordinate
        obtain ⟨b,rfl⟩ := lemma47SplitCompactComplexRestriction_surjective y coordinate
        exact DFunLike.congr_fun (congrArg WithConv.ofConv hp) b
      exact hmatch.symm ▸ (hver z).2
    have hDiagonalSpectator (p : K) (dmat : Fin r → ℂ)
        (hmat : (lemma47SignedWallNativePoint y p).val = Matrix.diagonal dmat)
        (hdmat : ∀ j, dmat (axes (.inr j)) = 1) : η p = 1 := by
      apply hInsert (G₀ p)
      have hAxes : axes ∘ Sum.inl = f ∘ Sum.inl := funext hActiveFrame
      have hBlock : (Matrix.diagonal dmat).submatrix (axes ∘ Sum.inl) (axes ∘ Sum.inl) = G p := by
        rw [hAxes, hG, endWallActiveMatrix, hmat]
      rw [hmat, endDiagonal_blocks axes dmat hdmat, hBlock] <;> rfl
    have hωℓ : η (σ₀ pℓ) = 1 := by
      refine hDiagonalSpectator (σ₀ pℓ) _ hℓNative (fun j ↦ if_neg ?_)
      intro h
      have hLine : axes (.inl i₀) = e (.inr ⟨.inr (.inr q), 0⟩) :=
        (hActiveFrame i₀).trans (prescribedEndFrame_line e q)
      cases (axes).injective (h.trans hLine.symm)
    have hωℓApply (w : ω) : η (σ₀ pℓ) w = w := by
      rw [hωℓ, Module.End.one_apply]
    have hParity : (-1 : ℂ) ^ aNorm ≠ (-1 : ℂ) ^ (aNorm - 1) := by
      change (-1 : ℂ) ^ (m + 1) ≠ (-1 : ℂ) ^ m
      rw [pow_succ]
      intro h
      have hn := pow_ne_zero m (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0))
      exact (show (-1 : ℂ) ≠ 1 by norm_num) (mul_left_cancel₀ hn (h.trans (mul_one _).symm))
    let ρZ : Representation ℂ K₀ Z.V := pointRepresentation («B» := B x) Z.coaction
    have hρℓ (z : Z.V) : ρZ pℓ z = (-1 : ℂ) ^ (aNorm - 1) • z :=
      prescribedEndReflection_coefficient e d hd he q aNorm k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H) z
    have hReflection₀ (u : I₁ → ℂ) (hu : u i₀ = 0) :
        θ₀ (σ₀ pℓ) u = (-1 : ℂ) ^ aNorm • u :=
      endNativeCompactType_reflection_axisKernel aNorm false i₀ (G₀ (σ₀ pℓ)) hℓ u hu
    have hReflection₁ (u : I₁ → ℂ) (hu : u i₀ = 0) :
        θ₁ (σ₀ pℓ) u = (-1 : ℂ) ^ aNorm • u :=
      endNativeCompactType_reflection_axisKernel aNorm true i₀ (G₀ (σ₀ pℓ)) hℓ u hu
    have hAxisMap := endTensorEvaluations (D := B y) («E» := B x) («P» := P) (Q := P₀)
      («I» := I₁) («W» := ω) i₀ Z (fun side ↦ V Z side) fineRestriction
      (fun side ↦ ev Z side) θ₀ θ₁ η
      (fun side ↦ prescribedWallRelativeEvaluation_common_equivariant (n := r) (m := m)
        (R := R) (j := j) (b := b) e d hd he S s href Z i side t v)
    have hLift := exists_prescribedWall_relativePointLift (n := r) (m := m) (R := R) (j := j) (b := b)
      e d hd he S s href Z i false t v («U» := (I₁ → ℂ) ⊗[ℂ] ω) c₀ (θ₀.tprod η) hc₀
    have hAxes := hAxisMap hLift pℓ ((-1 : ℂ) ^ aNorm) ((-1 : ℂ) ^ (aNorm - 1)) hParity hReflection₀ hReflection₁
      hωℓApply hρℓ hComp
    obtain ⟨pᵣ,hpᵣ⟩ := exists_prescribedEndResidualTurn_point e q y hzFrame
    let cᵣ := (G pᵣ).det ^ aNorm
    have hρᵣ : (lemma47SignedWallNativePoint y pᵣ).val =
        Matrix.diagonal (fun j ↦ if prescribedEndResidualTurn e j then -Complex.I else 1) := by
      change ((originalNativeSymplecticMatrixCoordinates r).points
        (BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y) pᵣ)).val = _
      rw [hpᵣ,wallSignCompactPoint_native]
    have hωᵣ : η pᵣ = 1 := by
      refine hDiagonalSpectator pᵣ _ hρᵣ (fun j ↦ if_neg ?_)
      intro h
      change decide (∃ k : Fin m, e (.inl k) = axes (.inr j)) = true at h
      obtain ⟨k, hk⟩ := of_decide_eq_true h
      have hAxis : axes (.inl k.castSucc) = e (.inl k) :=
        (hActiveFrame k.castSucc).trans (prescribedEndFrame_residual e q k)
      cases (axes).injective (hk.symm.trans hAxis.symm)
    have hcol : ∀ j, G pᵣ j i₀ = (1 : Matrix I₁ I₁ ℂ) j i₀ := by
      intro j
      rw [hG]
      exact prescribedEndResidualTurn_active_column e q y pᵣ hρᵣ j
    have hcᵣ : cᵣ ≠ 0 := pow_ne_zero _ (Matrix.GeneralLinearGroup.det_ne_zero (G₀ pᵣ))
    have hRaised := endTensorRaisedAfterTurn (D := B y) («E» := B x) («P» := P) (Q := P₀)
      («W» := ω) (m := m) i₀ Z (fun side ↦ V Z side) T (fun side ↦ ev Z side)
      θ₀ θ₁ η coeff j₀ j₁ (t' Jend) G G' hInverse hSource hTarget hΓ
      (prescribedWall_relativeEvaluation_separates e d hd he S s href Z i false t v)
      (fun Y z ↦ hP false Y z) (fun Y z ↦ hP true Y z)
    have hTinj := hRaised hK hN hAxes.1 hAxes.2 pᵣ cᵣ hcᵣ hωᵣ
      (fun u ↦ endNativeCompactType_axis_scale aNorm i₀ (G₀ pᵣ) hcol u)
      (prescribedEndTarget_adjoint e q y hzero pᵣ hpᵣ) hx
    exact hFromMultiplicity (θ₁.tprod η) E' hTinj

end ClassicalFPP.SectionFour
