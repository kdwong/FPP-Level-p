import ClassicalFPP.SectionFourProposition45WallDegree
import ClassicalFPP.SectionFourProposition45OppositeRay
import ClassicalFPP.SectionFourOrdinaryHaarPairing
import ClassicalFPP.SectionFourZeroSignFlagStages
import ClassicalFPP.SectionFourCentralDualSplitFlag

/-! The invariant form on the selected quotient in the mixed deformation. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

section Planes

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hp : 0 < s)
  (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "r" => m + 1
local notation "G" => centralOriginalCartanGeometry s hs hp η hη hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "P₀" => originalSymplecticCartanPair r
local notation "I₀" => centralOriginalInductionGeometry s hs hp η hη hlen hform
local notation "Fib" => fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
local notation "coords" => centralLinearLeviCoordinates s hs hp η hη hlen hform
local notation "Pℓ" => centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform


set_option maxHeartbeats 6500000 in
/-- The compact Haar pairing and detecting tensor on the selected quotient. -/
theorem moving_sign_planes_conclusion_of_selected_fibre
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J) (Z : Representations.{0} J.leviPair)
    (S : Finset L) (hS : S.card = j)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords))
      (coords).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G).splitSpace) (h : ℝ)
    (hreal : ∀ (X : (G).splitSpace) (X₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
      X.val.val = (1 : ℂ) ⊗ₜ[ℝ] X₀ → (ν X).im = 0)
    {Y : Representations.{0} (P₀).pairCoordinates}
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (hmoving : ∃ i ∈ centralSignRayLines hs hp η hη hlen hform ν h, i ∈ S)
    (q₀ : centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h 0 ⟶ Y)
    (hDual : MovingSignDualInitial q₀)
    (D : MovingSignRayIntertwiners
      (fun v ↦ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v.val)
      (fun v ↦ centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v.val) Y q₀ δ τ)
    (E' : ∀ v, (D.selectedSource v₀).V ≃ₗ[ℂ] (D.selectedSource v).V)
    (hE' : ∀ v, (E' v).toLinearMap.rTensor (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) ∘ₗ
        (D.selectedSource v₀).coact = (D.selectedSource v).coact ∘ₗ (E' v).toLinearMap)
    (hSelected :
      let C := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r
      let M := centralSignRayLines hs hp η hη hlen hform ν h
      let z := centralMovingLineDirection hs hp η hη hlen hform M
      let rayParameter (t : ℂ) := ν + t • z
      let I := J.data.outer
      let χ (t : ℂ) := J.data.outerSplit.character (rayParameter t)
      let X (t : ℂ) := J.data.ordinaryFrom Z (rayParameter t)
      let ev (t : ℂ) := I.parameterEvaluation (P₀).preservesBracket (χ t) Z
      ∀ (E : ∀ t, (X 0).V ≃ₗ[ℂ] (X t).V),
        (∀ t, (E t).toLinearMap.rTensor C ∘ₗ (X 0).coact = (X t).coact ∘ₗ (E t).toLinearMap) →
        (∀ t u, ev t (E t u) = ev 0 u) →
        ∀ (v : SignDeformationRay) u, E (v.val : ℂ) ((E 0).symm (Representations.linearMap (D.inclusion v₀) u)) =
          Representations.linearMap (D.inclusion v) (E' v u)) :
      MovingSignRayConclusion
        (fun v ↦ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v.val)
        (fun v ↦ centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v.val)
        Y q₀ δ τ := by
  classical
  let S_pos := fun v : SignDeformationRay ↦ centralSignOrdinaryRay hs hp η hη hlen hform J Z ν h v.val
  let S_neg := fun v : SignDeformationRay ↦ centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν h v.val
  let goal := MovingSignRayConclusion S_pos S_neg Y q₀ δ τ
  suffices goal from this
  let M := centralSignRayLines hs hp η hη hlen hform ν h
  have hLowerCoaction := exists_symplecticNativeLowerCoaction
    (originalNativeSymplecticMatrixCoordinates r) (originalNativeCompactWeightData r)
    (compactCoordinateAlgebraicPointsSeparate r)
  obtain ⟨d, hdF, hd⟩ := hLowerCoaction
  have hFibreDetection := centralSign_deformationDetection_of_prescribed_fibre
    hs hp η hη hlen hform J hJ Z S hS Z₀ δ τ hδ hτ d hd
  obtain ⟨hm, hdetect⟩ := hFibreDetection
  have hD4 := hdetect _ hmoving
  let compactCoordinates := compactSymplecticCoordinateAlgebra r
  let complexCompactCoordinates := ℂ ⊗[ℝ] compactCoordinates
  let K := points ℝ (Spec (CommRingCat.of compactCoordinates)) ℝ
  letI : CompactSpace K := compactSpace_originalCompactRealPoints r
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let κ := CompactRealPoints.pointHom compactCoordinates
  let ε := complexPointHom compactCoordinates
  have hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv) :=
    fun a b hab ↦ compactOriginalRealPoints_separating r a b (fun k ↦ hab (WithConv.toConv k))
  let mK : Measure K := Measure.haar
  let z := centralMovingLineDirection hs hp η hη hlen hform M
  let rayParameter (t : ℂ) := ν + t • z
  let I := J.data.outer
  let χ (t : ℂ) := J.data.outerSplit.character (rayParameter t)
  let X (t : ℂ) := J.data.ordinaryFrom Z (rayParameter t)
  let ev (t : ℂ) := I.parameterEvaluation (P₀).preservesBracket (χ t) Z
  let evOpp (v : SignDeformationRay) := I.parameterEvaluation (P₀).preservesBracket
    (J.data.outerSplit.character (-rayParameter (v.val : ℂ))) Z
  have hSmoothFlag := centralOrdinary_exists_flagSmoothScheme hs hp η hη hlen hform J
  obtain ⟨xSmooth, hxSmooth, ⟨flag⟩⟩ := hSmoothFlag
  have hInducingForm :=
    centralOrdinary_exists_positiveRealInducingForm_mixed_trace hs hp η hη hlen hform J Z S Z₀ ν hreal
  obtain ⟨p, hsP, hpP, _, hTrace⟩ := hInducingForm
  have hRightHaar : mK.IsMulRightInvariant := by
    let _ : SecondCountableTopology (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
      inferInstanceAs (SecondCountableTopology ((Fin r ⊕ Fin r) → (Fin r ⊕ Fin r) → ℝ))
    let _ : SecondCountableTopology (Matrix.symplecticGroup (Fin r) ℝ) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let _ : SecondCountableTopology ↥(symplecticOrthogonalSubgroup (Fin r)) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let _ : SecondCountableTopology K := (compactOriginalRealPointHomeomorph r).symm.secondCountableTopology
    exact isMulRightInvariant_haar_of_compact (K := K)
  have hPair (v : SignDeformationRay) :=
    @centralOrdinary_exists_oppositeHaarPairing r s j b hs hp η hη hlen hform
      (inferInstance : MeasurableSpace K) (inferInstance : BorelSpace K) (inferInstance : MeasurableMul K)
      J hJ xSmooth hxSmooth flag Z (rayParameter (v.val : ℂ)) mK
      (inferInstance : IsFiniteMeasure mK) (inferInstance : Measure.IsOpenPosMeasure mK)
      (inferInstance : Measure.IsMulLeftInvariant mK) hRightHaar p hsP hpP (hTrace M v.val)
  have hspan := centralOrdinaryParabolic_tangent_sum hs hp η hη hlen hform J
  have hOuterAffine :=
    J.outer_exists_affineAction (compactCoordinateAlgebraicPointsSeparate r) hspan ε hε Z ν z
  obtain ⟨E, hE, he, ζ, hζP, hζK, hAffine, hEval⟩ := hOuterAffine
  let π := I.parameterTransportedAction (P₀).preservesBracket Z χ E
  let Δ := (π 1).toLinearMap - (π 0).toLinearMap
  let ρ := signPointRestriction ε (X 0).coaction
  let α := signPointRestriction ε (P₀).adjoint
  let μ := signPointRestriction ε δ.action
  let θ := signPointRestriction ε τ.action
  have hspan' : I.parabolicData.parabolic.toSubmodule ⊔ (P₀).pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change I.parabolicData.parabolic.toSubmodule ⊔ (P₀).inclusion.range.toSubmodule = ⊤
    rw [(P₀).range_eq_fixed]
    exact hspan
  have hζ : ζ = z.comp J.splitProjection := by
    have hI (U : I.parabolicData.parabolic) (hU : U.val ∈ (P₀).pairCoordinates.inclusion.range) :
        U ∈ I.parabolicData.parabolicPair.inclusion.range := by
      apply J.outer_tangent_intersection
      change U.val ∈ (P₀).inclusion.range at hU
      rwa [(P₀).range_eq_fixed] at hU
    apply (I.exists_splitDifferentialExtension J.data.outerSplit z hspan' hI).unique ⟨hζP, hζK⟩
    refine ⟨fun U ↦ congrArg z (J.outer_split U).symm, fun U ↦ ?_⟩
    let a := (P₀).inclusion U
    have ha : a ∈ (P₀).inclusion.range := ⟨U, rfl⟩
    have hU : a ∈ (P₀).k :=
      (congrArg (fun Q : LieSubalgebra ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) ↦
        a ∈ Q) (P₀).range_eq_fixed).mp ha
    exact centralMovingLineDirection_compact_zero hs hp η hη hlen hform J M ⟨a, hU⟩
  have hζConj (Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
      ζ (realLieConjugation _ Y) = (starRingEnd ℂ) (ζ Y) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul c Y =>
      have hreal : (starRingEnd ℂ) (ζ ((1 : ℂ) ⊗ₜ[ℝ] Y)) = ζ ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [hζ]
        change (starRingEnd ℂ) (z (J.splitProjection (1 ⊗ₜ[ℝ] Y))) = z (J.splitProjection (1 ⊗ₜ[ℝ] Y))
        rw [centralMovingLineDirection_real hs hp η hη hlen hform J M Y, Complex.conj_ofReal]
      have hscalar (a : ℂ) : a ⊗ₜ[ℝ] Y = a • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change ζ ((starRingEnd ℂ c) ⊗ₜ[ℝ] Y) = (starRingEnd ℂ) (ζ (c ⊗ₜ[ℝ] Y))
      rw [hscalar c, hscalar (starRingEnd ℂ c), map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, hreal]
  obtain ⟨F, l, y, f, hf, hdet⟩ := hD4
  let b (t : ℂ) :
      letI := δ.action
      letI := (X t).coaction
      TauCeti.Comodule.Hom ℂ complexCompactCoordinates (Fin δ.dim → ℂ) (X t).V :=
    @TauCeti.Comodule.Hom.mk ℂ complexCompactCoordinates (Fin δ.dim → ℂ) (X t).V
      _ _ _ _ _ _ δ.action _ _ (X t).coaction (f (rayParameter t)) (hf (rayParameter t)).1
  have hMatch (t : ℂ) (u : Fin δ.dim → ℂ) : E t (b 0 u) = b t u := by
    have hEqual (u : Fin δ.dim → ℂ) : ev t (b t u) = ev 0 (b 0 u) :=
      (LinearMap.congr_fun (hf (rayParameter t)).2 u).trans
        (LinearMap.congr_fun (hf (rayParameter 0)).2 u).symm
    exact I.parameterTransportedAction_matches_compactMap (P₀).preservesBracket Z hspan' χ E hE he
      δ.action t (b 0) (b t) hEqual u
  let a : μ.IntertwiningMap ρ := signPointComoduleMorphism ε δ.action (X 0).coaction (b 0)
  let U := SectionThree.algebraicCompactDirectionTensorMap ρ μ a α Δ
    (I.parameterMovingAction_covariant (P₀).preservesBracket Z ε χ E hE)
  obtain ⟨lower, hLower⟩ := hdF
  let _ : Module.Free ℂ complexCompactCoordinates := Module.Free.of_divisionRing ..
  let _ : Module.Flat ℂ complexCompactCoordinates := Module.Flat.of_free
  letI := d
  letI := (P₀).adjoint
  letI := (originalNativeCompactWeightData r).noncompact.instComodule
  let L₀ := (originalNativeCompactWeightData r).noncompact.subtype.comp lower
  let lowerInclusion : (signPointRestriction ε d).IntertwiningMap α :=
    signPointComoduleMorphism ε d (P₀).adjoint L₀
  let i := ((originalNativeSymplecticMatrixCoordinates r).lie.symm.toLinearMap).comp symplecticLower
  have hl (B : symmetricMatrices (Fin r)) : lowerInclusion B = i B := by
    change ((lower.toLinearMap B).val : _) = _
    rw [hLower]
    rfl
  have hy : y.val ∈ isotypic θ ((signPointRestriction ε d).tprod μ) := by
    rw [originalRealCompact_tensor_isotypic_eq r d δ.action τ.action]
    exact y.property
  let y₀ : isotypic θ (α.tprod μ) := ⟨lowerInclusion.rTensor μ y, intertwiner_mem_isotypic θ (lowerInclusion.rTensor μ) hy⟩
  have hev (t : ℂ) (Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) (u : Fin δ.dim → ℂ) :
      ev 0 (π t Y (a u)) = ev t ((X t).action Y (b t u)) := by
    change ev 0 ((E t).symm ((X t).action Y (E t (b 0 u)))) = _
    let y := (X t).action Y (b t u)
    exact (congrArg (fun w ↦ ev 0 ((E t).symm ((X t).action Y w))) (hMatch t u)).trans
      (((he t ((E t).symm y)).symm).trans (congrArg (ev t) ((E t).apply_symm_apply y)))
  have hfEval : (l.comp (ev 0)).comp (U.toLinearMap.comp (lowerInclusion.rTensor μ).toLinearMap) =
      ordinaryEvaluatedLieAction i (ev 1) (X 1).action.toLinearMap l (f (rayParameter 1)) -
        ordinaryEvaluatedLieAction i (ev 0) (X 0).action.toLinearMap l (f (rayParameter 0)) := by
    apply TensorProduct.ext'
    intro B u
    change l (ev 0 (π 1 (lowerInclusion B) (a u) - π 0 (lowerInclusion B) (a u))) = _
    have e₁ := (hev 1 (lowerInclusion B) u).trans
      (congrArg (fun q ↦ ev 1 ((X 1).action q (b 1 u))) (hl B))
    have e₀ := (hev 0 (lowerInclusion B) u).trans
      (congrArg (fun q ↦ ev 0 ((X 0).action q (b 0 u))) (hl B))
    exact (congrArg l (map_sub (ev 0) _ _)).trans
      ((congrArg l (congrArg₂ (· - ·) e₁ e₀)).trans (map_sub l _ _))
  have hDet : ev 0 (U y₀) ≠ 0 := by
    intro hz
    have hval := LinearMap.congr_fun hfEval y.val
    change l (ev 0 (U y₀)) = _ at hval
    let evaluated (ξ : Module.Dual ℂ (G).splitSpace) :=
      ordinaryEvaluatedLieAction i
        (I.parameterEvaluation (P₀).preservesBracket (J.data.outerSplit.character ξ) Z)
        (J.data.ordinaryFrom Z ξ).action.toLinearMap l (f ξ)
    have h₀ : evaluated (rayParameter 0) = evaluated ν :=
      congrArg evaluated ((congrArg (fun z ↦ ν + z) (zero_smul ℂ z)).trans (add_zero ν))
    have h₁ : (evaluated (rayParameter 1) - evaluated (rayParameter 0)) y.val = 0 :=
      hval.symm.trans ((congrArg l hz).trans (map_zero l))
    exact (hdet ν 1 one_ne_zero)
      ((congrArg (fun F ↦ (evaluated (rayParameter 1) - F) y.val) h₀).symm.trans h₁)
  unfold goal
  exact D.conclusion_of_compactHaar hDual (X 0) (fun v ↦ E (v.val : ℂ)) (fun v ↦ hE (v.val : ℂ))
    E' hE' (hSelected E hE he)
    (π 0).toLinearMap Δ (fun v Y ↦ LinearMap.ext (hAffine (v.val : ℂ) Y))
    (I.parameterMovingAction_covariant (P₀).preservesBracket Z κ χ E hE)
    (ev 0) (fun v ↦ ev (v.val : ℂ)) evOpp (fun v ↦ he (v.val : ℂ)) ζ hζConj
    (centralMovingLineLevi hs M) (fun Y hY ↦ by
      rw [hζ]
      exact centralAmbientMovingLineDirection_zero_on_derived hs hp η hη hlen hform J M Y hY)
    (fun Y x ↦ (hEval 1 Y x).trans (congrArg (fun z : ℂ ↦ z • ev 0 x) (one_mul _))) mK p hPair
    (fun v ↦ hm (rayParameter (v.val : ℂ))) a U (fun _ _ ↦ rfl)
    ⟨y₀, movingSign_noncompactTensor_mem_range δ lower.toLinearMap y.val, hDet⟩

end Planes

end ClassicalFPP.SectionFour
