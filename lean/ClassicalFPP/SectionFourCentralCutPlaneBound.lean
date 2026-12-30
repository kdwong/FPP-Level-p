import ClassicalFPP.SectionFourCentralCutInducedProduct
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourCentralCutCoarseProduct
import ClassicalFPP.SectionFourCentralCutPlaneCoinduction
import AlgebraicFPP.Symplectic.InverseCoordinateCoaction
import ClassicalFPP.LieRestrictionTensor
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralCutPlaneTensor

/-! The plane estimate obtained by restricting the normalized fine character to the central cut. -/

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false
set_option maxRecDepth 4300
set_option Elab.async false
set_option cleanup.letToHave false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.RationalCoinduction
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ

variable {s j b : ℕ} (hs : 2 * s ≤ (contentLevelIndexSet (centralContentValue ∘ signedContent μ) 0).card) (hp : 0 < s) (hlen : 2 * s + j + b = (contentLevelIndexSet (centralContentValue ∘ signedContent μ) 0).card)
  (hηform : ∀ i, centralContentFactorWeight μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "h₀" => central_signedContent_ne_zero s hp (η) hlen hηform
local notation "Q" => originalContentParabolic r (η) (hη) (h₀)
local notation "centralGeometry" => centralOriginalCartanGeometry s hs hp (η) (hη) hlen hηform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "commonCompact" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs (η)
local notation "I" => centralOriginalInductionGeometry s hs hp (η) (hη) hlen hηform
local notation "centralWeights" => originalNativeCompactWeightData r
local notation "P" => originalSymplecticCartanPair r
local notation "Fib" => fun k : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = k}
local notation "PL" => centralOriginalOrdinaryLeviPair s hs hp (η) (hη) hlen hηform
local notation "C₀" => centralLinearLeviCoordinates s hs hp (η) (hη) hlen hηform

private local instance (J : OrdinaryInduction.SRV.InductionGeometry (centralGeometry) (O) (commonCompact)) :
    J.leviPair.Presentation := J.leviPresentation
private local instance (J : OrdinaryInduction.SRV.InductionGeometry (centralGeometry) (O) (commonCompact)) :
    J.cartanPair.Presentation := J.cartanPresentation

section IntermediateSelection

variable (hcentral : signedContent (centralContentFactorWeight μ) ≠ 0) (hf : signedContent μ ≠ 0) (hc : centralContentValue ∘ signedContent μ ≠ 0)
local notation "Qᵢ" => originalContentParabolic r η hη hcentral

local notation "Pa" => originalSymplecticCartanPair n
local notation "Da" => originalNativeCompactWeightData n
local notation "Af" => originalContentParabolic n μ hμ hf
local notation "Cf" => originalContentBottomLayerCartan n μ hμ hf
local notation "Ac" => centralContentParabolic n μ hμ hc
local notation "Cc" => centralContentBottomLayerCartan n μ hμ hc
local notation "intermediateValue" => centralContentIntermediateValue
local notation "hm" => centralContentIntermediate_ne_zero μ hc
local notation "Am" => contentTransformParabolic n μ hμ intermediateValue
  centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm
local notation "Cm" => contentTransformBottomLayerCartan n μ hμ intermediateValue
  centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm
local notation "Nmc" => centralContentIntermediateNestedData μ hμ hc
local notation "E" => centralContentIntermediateLieEquiv μ hμ
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
variable (Zc : ABPTV.CorrespondingLeviDatum (centralContentBottomLayerCartan n μ hμ hc) X
  (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
  (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
variable (L : CentralContentSelectedFactors μ hμ hc Zc)

local notation "axes" => zeroContentProductAxes c
local notation "cz" => c ∘ (axes).symm ∘ Sum.inr
local notation "Y" => zeroGradeObject cz (zeroContentProductAxes_zero_grading c) L.W L.W_harishChandra
local notation "k" => (nonzeroContentIndexSet c).card
local notation "Pₑ" => originalGradedLeviPair k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
local notation "intermediateProductEquiv" => centralContentIntermediate_productEquivalence μ hμ

set_option allowUnsafeReducibility true in
attribute [local irreducible] RationalAdjunction.module Representations.zuckermanFunctor
  Representations.zuckermanDerived

set_option maxHeartbeats 6700000 in
/-- The selected fine module of the actual central factor, with the
unchanged exterior factor, induces to the selected coarse module in
the relative middle degree. The injection uses the original central
axes. -/
private theorem centralCut_intermediate_inducing_product
    (h23 : ABPTV.Theorem23Statement P)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).IsIrreducible)
    (hδ : (centralWeights).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) :
    let B := originalContentBottomLayerInput r η hη hcentral Y δ hY hδ hwt
    let M := (B.selectedLevi h23).inducing
    ∃ (W : Representations.{0} (Am).leviPair) (T : M.V →ₗ[ℂ] W.V),
      Function.Injective T ∧
      (∀ (x : (Qᵢ).l) v, T (M.action x v) = W.action (E (x, 0)) (T v)) ∧
      InLeviAdmissiblePacket Cm (@Sub.sub (Module.Dual ℂ (originalNativeCompactCartan n)) inferInstance α ((Am).rhoU.comp (Cm).includeCompact)) W ∧
      RelativePacketSubquotient Nmc Cc (@Sub.sub (Module.Dual ℂ (originalNativeCompactCartan n)) inferInstance α ((Ac).rhoU.comp (Cc).includeCompact)) W Zc.inducing := by
  intro B M
  proof_checkpoint "central cut: 204 let Vₑ : Representations"
  let Vₑ : Representations.{0} Pₑ := L.Y
  let W := centralCut_intermediateTensor μ hμ hcentral hc M Vₑ
  have hTensor := centralCut_intermediate_actions μ hμ hcentral hc M Vₑ
  let T := Classical.choose hTensor
  have hT := (Classical.choose_spec hTensor).1
  letI : Nontrivial Vₑ.V := L.Y_irreducible.1
  have hu := exists_ne (0 : Vₑ.V)
  proof_checkpoint "central cut: 211 have hIn := centralCut_t"
  have hIn := centralCut_tensor_inclusion M.action Vₑ.action W.action (E) T
    (map_zero Vₑ.action) hT (Classical.choose hu) (Classical.choose_spec hu)
  refine ⟨W, Classical.choose hIn, (Classical.choose_spec hIn).1, (Classical.choose_spec hIn).2,
    centralCut_intermediate_lowest μ hμ hcentral hc Zc L h23 δ hY hδ hwt, ?_⟩
  refine ⟨?_, Zc.lowestType, Zc.lowestWeight, Zc.lowest.1, Zc.lowest.2.1, Zc.levi_lambda⟩
  let A := (Qᵢ).rightCohomologicalInduction (Qᵢ).degree M
  let U := ((Nmc).relative.rightInductionFunctor (Ac).levi_preservesBracket (Nmc).relative.degree).obj W
  let F := centralCut_coarseSymplecticProductEquivalence μ
  proof_checkpoint "central cut: 219 let eI := Classical.choi"
  let eI := Classical.choice (centralCut_induced_product μ hμ hcentral hc Zc L h23 δ hY hδ hwt)
  let eC := Classical.choice (centralCut_coarse_product μ hμ hc Zc L)
  proof_checkpoint "central cut: 221 let R := (B.selectedLevi"
  let R := (B.selectedLevi h23).realization
  have h₁ : Representations.IsSubquotient (Y).obj A :=
    ⟨R.source, R.inclusion, R.quotient, R.injective, R.surjective⟩
  have h₂ : Representations.IsSubquotient Vₑ Vₑ :=
    ⟨Vₑ, 𝟙 Vₑ, 𝟙 Vₑ, Representations.injective_of_mono (𝟙 Vₑ), Representations.surjective_of_epi (𝟙 Vₑ)⟩
  exact productPairTensor_isPairSubquotient_of_equiv (P).pairCoordinates Pₑ
    (centralCut_coarseProduct_separate μ) F.symm
    (F.inverse.mapIso eC ≪≫ (F.unitIso.app Zc.inducing).symm)
    (F.inverse.mapIso eI ≪≫ (F.unitIso.app U).symm) h₁ h₂

private theorem centralCut_intermediate_positive_iff
    (x : originalGradedLevi r (signedContent η)) :
    (E (x, 0)).val ∈ originalGradedRadical n (originalLowestPositiveVector μ) ↔
      x.val ∈ originalGradedRadical r (originalLowestPositiveVector η) :=
  (iff_of_eq (congrArg (fun y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ ↦
    y ∈ originalGradedRadical n (originalLowestPositiveVector μ))
    (centralContentIntermediateLieEquiv_include μ hμ x))).trans
      (centralContentFactor_positive_iff μ hμ x.val)
set_option maxHeartbeats 4350000 in
/-- The actual central fine inducing module has the restriction of the
original ambient fine character. The intermediate coarsening leaves the
central grading unchanged. -/
theorem centralCut_selected_fine_character
    (h23a : ABPTV.Theorem23Statement Pa)
    (h23 : ABPTV.Theorem23Statement P)
    (δa : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδa : (Da).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δa) (hwta : (Da).IsHighestWeight δa ωμ)
    (Zf : ABPTV.CorrespondingLeviDatum Cf X ωμ α)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).IsIrreducible)
    (hδ : (centralWeights).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) :
    let B := originalContentBottomLayerInput r η hη hcentral Y δ hY hδ hwt
    (Qᵢ).HasLeviInfinitesimalCharacter (B.selectedLevi h23).inducing
      (zeroFactorFullParameter c Zf.parameter) := by
  intro B
  let M := (B.selectedLevi h23).inducing
  let J := contentTransformBottomLayerInput n μ hμ intermediateValue centralContentIntermediateValue_monotone
    centralContentIntermediateValue_odd hm X δa hX hδa hwta
  proof_checkpoint "central cut: 259 let Zm := J.selectedLevi"
  let Zm := J.selectedLevi h23a
  have hIntermediateInducing :=
    centralCut_intermediate_inducing_product μ hμ hcentral hc Zc L h23 δ hY hδ hwt
  obtain ⟨W, T, hT, hLie, hW, hSub⟩ := hIntermediateInducing
  proof_checkpoint "central cut: 263 have hRelativeInducing :"
  have hRelativeInducing := selectedFine_iso_relative_inducing Nmc δa hX hδa hwta
    (contentTransformBottomCartan_isLambdaA n μ hμ intermediateValue centralContentIntermediateValue_monotone
      centralContentIntermediateValue_odd hm)
    (contentTransformBottomCartan_contains n μ hμ intermediateValue centralContentIntermediateValue_monotone
      centralContentIntermediateValue_odd hm)
    (contentTransformBottomCartan_contains n μ hμ centralContentValue centralContentValue_monotone
      centralContentValue_odd hc) Zm Zc W hW hSub
  proof_checkpoint "central cut: 270 obtain ⟨e⟩ := hRelativeI"
  obtain ⟨e⟩ := hRelativeInducing
  let R := Representations.linearMap e.inv
  have hR : Function.Injective R := Representations.injective_of_mono e.inv
  let U := R.comp T
  have hU (x : (Qᵢ).l) (v : M.V) : U (M.action x v) = Zm.inducing.action (E (x, 0)) (U v) := by
    exact (congrArg R (hLie x v)).trans
      ((Representations.morphism_intertwines e.inv).1 (E (x, 0)) (T v))
  let ψ := @Sub.sub (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
    (@Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance Zf.parameter (Af).rhoU)
    (Am).rhoU
  have hZm : (Am).HasLeviInfinitesimalCharacter Zm.inducing ψ :=
    contentTransform_selected_character_common_ambient n μ hμ hf intermediateValue
      centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm
      δa hX hδa hwta Zf Zm

  proof_checkpoint "central cut: 285 have hNi (x : (Qᵢ).leviP"
  have hNi (x : (Qᵢ).leviPositiveRootSubalgebra) : E (x.val, 0) ∈ (Am).leviPositiveRootSubalgebra :=
    (centralCut_intermediate_positive_iff μ hμ x.val).2 x.property
  have hNr (x : (Am).leviPositiveRootSubalgebra) : ((E).symm x.val).1 ∈ (Qᵢ).leviPositiveRootSubalgebra :=
    (centralCut_intermediate_positive_iff μ hμ ((E).symm x.val).1).1 (centralCut_positive_projection Am (E) x)
  have hi := centralContentIntermediateCartanInclusion_square μ hμ
  have hr := centralContentIntermediateCartanRestriction_square μ hμ
  have hρ := positiveLeviFactor_rhoL Qᵢ Am E (zeroFactorCartanInclusion c) hi hNi hNr
  have hM := leviCharacter_of_productFactor Am Qᵢ E (zeroFactorCartanInclusion c)
    (zeroFactorCartanRestriction c) hi hr hNi hNr hρ Zm.inducing ψ hZm M U (hR.comp hT) hU
  have hψ : zeroFactorFullParameter c ψ = zeroFactorFullParameter c Zf.parameter :=
    centralContentIntermediate_parameter_restriction μ hμ hf hm hcentral Zf.parameter
  exact Eq.mp (congrArg (fun χ : Module.Dual ℂ (originalNativeFullCartan r) ↦
    (Qᵢ).HasLeviInfinitesimalCharacter M χ) hψ) hM

end IntermediateSelection

set_option backward.isDefEq.respectTransparency false in
/-- The character comparison at the central cut suffices on the target of
the inner surjection accompanying the prescribed ordinary quotient. The
ambient half-content bounds then give the bound on every prescribed plane. -/
theorem centralCut_plane_bound_of_normalized_character
    (hf : signedContent μ ≠ 0)
    (J : OrdinaryInduction.SRV.InductionGeometry (centralGeometry) (O) (commonCompact))
    (γ : Representations.{0} J.cartanPair)
    (hγ : OrdinaryInduction.IsFineAt γ ((centralGeometry).lambda - (centralGeometry).rhoU))
    (ν : Module.Dual ℂ (centralGeometry).splitSpace)
    (M : Representations.{0} (Q).leviPair) (x : M.V) (hx : x ≠ 0)
    (q : J.data.innerPrincipal γ ν ⟶ M) (hq : Function.Surjective (Representations.linearMap q))
    (fineParameter : Module.Dual ℂ (originalNativeFullCartan n))
    (hchar : (Q).HasLeviInfinitesimalCharacter M (zeroFactorFullParameter c fineParameter))
    {ℓ : ℝ}
    (hlow : ∀ i : Fin n, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
          (fineParameter + (show Module.Dual ℂ (originalNativeFullCartan n) from
            (originalContentParabolic n μ hμ hf).rhoU)) i).re| ≤ ℓ) :
    ∀ (k : Fin (r - s)), k.val < s →
      |(centralSignSplitCoordinate hs hp (η) (hη) hlen hηform ν k).re / 2| + 1 / 2 ≤ ℓ := by
  intro k hk
  exact centralFineLevi_plane_bound_of_half_content hs hp (η) (hη) hlen hηform
    J γ hγ ν M x hx q hq (zeroFactorFullParameter c fineParameter) hchar ℓ
    (centralContentFactor_half_restored_bound μ hμ hf (h₀) fineParameter hlow) k hk

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.ComparisonData.innerPrincipal
  OrdinaryInduction.NormalizedData.parameterFunctor ABPTV.BottomLayerInput.selectedLevi

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency true in
/-- Applying the real SR--V realization to the selected central module gives
an ordinary quotient and a plane bound at one and the same parameter. The
stages comparison is used only for the character of the selected fine Levi. -/
theorem centralCut_bounded_plane_datum_of_srv
    (hf : signedContent μ ≠ 0)
    (h23 : ABPTV.Theorem23Statement (P))
    (hSRV : (I).RealLanglandsRealizationStatement)
    (hclass : ∀ J : OrdinaryInduction.SRV.InductionGeometry (centralGeometry) (O) (commonCompact),
      OrdinaryInduction.SRV.InductionGeometry.LinearDiscreteSeriesClassificationStatement
        (O₀ := centralOriginalOrdinaryCompactCoordinateAlgebra s hs) (Fib) J)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (centralWeights).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ ((η) i : ℂ))))
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r (η) (hη)).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0)
    (fineParameter : Module.Dual ℂ (originalNativeFullCartan n))
    (hchar : let L := originalContentBottomLayerInput r (η) (hη) (h₀) Y δ hY hδ hwt
      (Q).HasLeviInfinitesimalCharacter (L.selectedLevi h23).inducing
        (zeroFactorFullParameter c fineParameter))
    {ℓ : ℝ}
    (hlow : ∀ i : Fin n, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
          (fineParameter + (show Module.Dual ℂ (originalNativeFullCartan n) from
            (originalContentParabolic n μ hμ hf).rhoU)) i).re| ≤ ℓ) :
    ∃ J : OrdinaryInduction.SRV.InductionGeometry (centralGeometry) (O) (commonCompact),
      (I).SameCompactRestrictions J ∧
      ∃ (Z : Representations.{0} J.leviPair) (S : Finset (centralOrdinaryLineIndices (n := r) s))
        (ν : Module.Dual ℂ (centralGeometry).splitSpace),
        S.card = j ∧ J.IsDominant ν ∧
        (∀ (H : (centralGeometry).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
          H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0) ∧
        Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
          (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (PL) (C₀))
          (C₀).compact (centralOrdinarySubsetSign s hs S)) ∧
        OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
          (J.data.ordinaryFrom Z ν) ∧
        ∀ (k : Fin (r - s)), k.val < s →
          |(centralSignSplitCoordinate hs hp (η) (hη) hlen hηform ν k).re / 2| + 1 / 2 ≤ ℓ := by
  have hDatum := centralPlaneInducingDatum_and_fineLevi_of_srv s hs hp (η) (hη) hlen hηform
    h23 hSRV hclass Y δ hY hδ hwt ψ hψ hreal
  -- Keep the realizing geometry, coefficient and continuous parameter fixed.
  refine Exists.imp ?_ hDatum
  intro J
  refine And.imp_right ?_
  refine Exists.imp ?_
  intro Z
  refine Exists.imp ?_
  intro S
  refine Exists.imp ?_
  intro ν
  -- Only the last clause, concerning the inner quotient, changes.
  iterate 5 refine And.imp_right ?_
  intro hInner
  refine Exists.elim hInner.2 fun γ hγ ↦ Exists.elim hγ.2.2 fun q hq ↦ ?_
  -- Infer the target directly from the inner quotient map.
  have bound {U : Representations.{0} (Q).leviPair}
      (p : J.data.innerPrincipal γ ν ⟶ U) (hp' : Function.Surjective (Representations.linearMap p))
      (hu : Nontrivial U.V)
      (hχ : (Q).HasLeviInfinitesimalCharacter U (zeroFactorFullParameter c fineParameter)) :=
    let _ : Nontrivial U.V := hu
    let hx := exists_ne (0 : U.V)
    centralCut_plane_bound_of_normalized_character μ hμ hs hp hlen hηform hf
      J γ hγ.1 ν U (Classical.choose hx) (Classical.choose_spec hx) p hp' fineParameter hχ hlow
  have hBound := bound q hq
  let L := originalContentBottomLayerInput r (η) (hη) (h₀) Y δ hY hδ hwt
  exact hBound (L.selectedLevi h23).irreducible.1 hchar

end ClassicalFPP.SectionFour
