import AlgebraicFPP.Symplectic.ExteriorCohomologyIso
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourCentralCutCoarseProduct
import ClassicalFPP.SectionFourCentralCutPlaneCoinduction
import AlgebraicFPP.Symplectic.InverseCoordinateCoaction
import ClassicalFPP.LieRestrictionTensor
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralCutPlaneTensor

/-! Compatibility of the induced product with the central cut. -/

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

section InducingProduct

-- Apply the two derived comparisons directly in symplectic coordinates.
private def centralCut_inverse_component {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    {F G : D₁ ⥤ D₂} (e : F ≅ G) (x : D₁) : G.obj x ≅ F.obj x :=
  (e.app x).symm

set_option maxHeartbeats 1050000 in
private def centralCut_relative_component (W : Representations.{0} (Am).leviPair) :
    let R' := (Nmc).relative
    let r' := productPairCoordinates_restrictFirst (P).pairCoordinates Pₑ (Qᵢ).compactPairRestriction
    let hE := originalGradedLevi_preservesBracket k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
    let Γ' := Representations.zuckermanDerived
      (productPairCoordinates_preservesBracket (P).pairCoordinates Pₑ (P).preservesBracket hE)
      (productPairCoordinates_preservesBracket (Qᵢ).ambientPair Pₑ (Qᵢ).ambient_preservesBracket hE)
      r'.coordinate.toCoalgHom.toLinearMap (Qᵢ).degree
    Γ'.obj ((centralCut_fineAmbientEquivalence μ hμ hcentral hc).functor.obj
      (R'.normalizedCoinductionFunctor.obj W)) ≅
    (centralCut_coarseSymplecticProductEquivalence μ).functor.obj
      ((R'.rightInductionFunctor (Ac).levi_preservesBracket R'.degree).obj W) := by
  proof_checkpoint "central cut: 127 intro R' r' hE Γ'"
  intro R' r' hE Γ'
  let dₑ := c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr
  let eD := centralCut_relativeDerivedTransport μ hμ hcentral hc (Qᵢ).degree
  let e := centralCut_inverse_component eD (R'.normalizedCoinductionFunctor.obj W)
  proof_checkpoint "central cut: 140 have hdegree : R'.degree"
  have hdegree : R'.degree = (Qᵢ).degree := centralContentIntermediate_relative_degree μ hμ hc hcentral
  let induced (d : ℕ) := (centralCut_coarseSymplecticProductEquivalence μ).functor.obj
    ((R'.rightInductionFunctor (Ac).levi_preservesBracket d).obj W)
  let e' : _ ≅ induced (Qᵢ).degree := e
  exact e' ≪≫ eqToIso (congrArg induced hdegree.symm)

set_option maxHeartbeats 5500000 in
theorem centralCut_induced_product
    (h23 : ABPTV.Theorem23Statement P)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).IsIrreducible)
    (hδ : (centralWeights).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) :
    let B := originalContentBottomLayerInput r η hη hcentral Y δ hY hδ hwt
    let M := (B.selectedLevi h23).inducing
    let W := centralCut_intermediateTensor μ hμ hcentral hc M L.Y
    let U := ((Nmc).relative.rightInductionFunctor (Ac).levi_preservesBracket (Nmc).relative.degree).obj W
    Nonempty (productPairTensor (P).pairCoordinates Pₑ (centralCut_coarseProduct_separate μ)
      ((Qᵢ).rightCohomologicalInduction (Qᵢ).degree M) L.Y ≅
      (centralCut_coarseSymplecticProductEquivalence μ).functor.obj U) := by
  proof_checkpoint "central cut: 159 intro B M W U"
  intro B M W U
  let Vₑ : Representations.{0} Pₑ := L.Y
  let z : (Qᵢ).q := LieSubalgebra.inclusion (Qᵢ).levi_le_parabolic (Qᵢ).gradingInLevi
  let C₁ := originalContentBottomLayerCartan r η hη hcentral
  let Z := B.selectedLevi h23
  let s₁ := Z.lowestWeight C₁.compactGrading + (Qᵢ).determinantTrace (Qᵢ).gradingInLevi
  proof_checkpoint "central cut: 165 have hs₁ (v : M.V) : ((Q"
  have hs₁ (v : M.V) : ((Qᵢ).normalizedParabolic M).action z v = s₁ • v := by
    change ((Qᵢ).normalizedLevi M).action ((Qᵢ).projection z) v = _
    have hz : (Qᵢ).projection z = (Qᵢ).gradingInLevi :=
      (Qᵢ).projection_levis (Qᵢ).gradingInLevi
    exact (congrArg (fun x : (Qᵢ).l ↦ ((Qᵢ).normalizedLevi M).action x v) hz).trans
      (C₁.normalizedLevi_grading_of_occurring_highestWeight M Z.parameter Z.character
        Z.lowestType Z.lowestWeight Z.lowest.2.1 Z.lowest.1 v)
  proof_checkpoint "central cut: cohomology of the exterior tensor"
  have hV : HasFiniteMultiplicities Vₑ.coaction := L.Y.admissible L.Y_harishChandra
  proof_checkpoint "central cut: admissible"
  have eC := centralCut_product_coinduced μ hμ hcentral hc M Vₑ s₁ hs₁
  proof_checkpoint "central cut: coinduced"
  let eR := centralCut_relative_component μ hμ hcentral hc W
  proof_checkpoint "central cut: relative"
  let Z₁ := (centralCut_fineAmbientEquivalence μ hμ hcentral hc).functor.obj
    ((Nmc).relative.normalizedCoinductionFunctor.obj W)
  let Z₂ := (centralCut_coarseSymplecticProductEquivalence μ).functor.obj U
  exact exterior_cohomology_iso («P» := (P)) (Qᵢ) Pₑ (centralCut_coarseProduct_separate μ)
    (centralCut_fineProduct_separate μ) Vₑ hV M (Qᵢ).degree (U := Z₁) (V := Z₂) eC eR

end InducingProduct

end IntermediateSelection
end ClassicalFPP.SectionFour
