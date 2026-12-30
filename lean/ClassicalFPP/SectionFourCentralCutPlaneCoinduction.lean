import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourCentralCutProductTransport
import ClassicalFPP.SectionFourProposition45Auxiliary

/-! The plane estimate obtained by restricting the normalized fine character to the central cut. -/

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false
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

private theorem centralCut_point_test
    {A B g h D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [AddCommGroup D] [Module ℂ D]
    (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)
    (P₁ : GKCoordinates (ℂ ⊗[ℝ] A) p) [P₁.Presentation] (P₂ : GKCoordinates (ℂ ⊗[ℝ] B) q) [P₂.Presentation]
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (Z : Representations.{0} P₁) (W : Representations.{0} P₂) (T : Z.V ⊗[ℂ] W.V ≃ₗ[ℂ] D)
    (δ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) W.V) (hδ : W.coaction = δ)
    (b : (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) →ₐ[ℂ] ℂ) (ρ : Module.End ℂ D)
    (hρ : ∀ (v : Z.V) (w : W.V),
      T (atPoint (B := ℂ ⊗[ℝ] A) (b.comp (productCoordinateInl A B).toAlgHom) Z.coaction v ⊗ₜ[ℂ]
        atPoint (B := ℂ ⊗[ℝ] B) (b.comp (productCoordinateInr A B).toAlgHom) δ w) =
      ρ (T (v ⊗ₜ[ℂ] w))) :
    ∀ z, T (atPoint b (productParabolicCoefficient p q P₁ P₂ hC Z W).coaction z) = ρ (T z) := by
  have h : T.toLinearMap.comp
      (atPoint b (productParabolicCoefficient p q P₁ P₂ hC Z W).coaction) =
      ρ.comp T.toLinearMap := by
    rw [productParabolicCoefficient_coaction]
    apply TensorProduct.ext'
    intro v w
    subst δ
    exact (congrArg T (productPairTensor_atPoint (A := A) (B := B) P₁ P₂ hC Z W b v w)).trans
      (hρ v w)
  exact LinearMap.congr_fun h

section
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
variable {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

private theorem relative_twisted_differential (M : Representations.{0} L)
    (z : N.parabolic) (v : M.V) :
    (N.normalizedInflationFunctor.obj M).action z v =
      M.action (N.projection z) v + N.determinant.differential z • v :=
  pairCharacterTwist_action N.determinant
    ((Representations.restrictLieFunctor N.projection N.projection_inclusion
      N.projection_adjoint).obj M) z v

end

section
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

private theorem normalized_first_differential
    (Z : Representations.{0} Q.leviPair) (x : Q.q) (v : Z.V) :
    (Q.normalizedParabolic Z).action x v = Z.action (Q.projection x) v +
      LinearMap.trace ℂ Q.u (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic
        (Q.projection x))) • v :=
  Q.leviDeterminantTwist_apply Z.action (Q.projection x) v

private theorem normalized_first_points
    (Z : Representations.{0} Q.leviPair) (p : B →ₐ[ℂ] ℂ) (v : Z.V) :
    atPoint p (Q.normalizedParabolic Z).coaction v =
      p Q.determinantCharacter • atPoint p Z.coaction v := by
  have hM : (Q.normalizedParabolic Z).coaction = (Q.normalizedLevi Z).coaction :=
    Representations.inflate_coaction Q.projection Q.parabolic_projection_inclusion
      Q.projection_rational (Q.normalizedLevi Z)
  rw [hM]
  exact Q.normalizedLevi_atPoint_action Z p v

end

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

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2200000 in
theorem centralCut_product_coinduced
    (M : Representations.{0} (Qᵢ).leviPair) (Vₑ : Representations.{0} Pₑ) (s₁ : ℂ)
    (hs₁ : ∀ v : M.V, ((Qᵢ).normalizedParabolic M).action
      (LieSubalgebra.inclusion (Qᵢ).levi_le_parabolic (Qᵢ).gradingInLevi) v = s₁ • v) :
    let W := centralCut_intermediateTensor μ hμ hcentral hc M Vₑ
    let R' := (Nmc).relative
    let T' := centralCut_fineAmbientEquivalence μ hμ hcentral hc
    Nonempty (productPairTensor (Qᵢ).ambientPair Pₑ (centralCut_fineProduct_separate μ)
      ((Qᵢ).normalizedCoinduced M) Vₑ ≅ T'.functor.obj (R'.normalizedCoinductionFunctor.obj W)) := by
  intro W R' T'
  let gₑ := originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
  let jₑ : gₑ →ₗ⁅ℂ⁆ gₑ := LieHom.id
  have hjₑ : Function.Injective jₑ := Function.injective_id
  let qₑ := jₑ.range
  let Qₑ := RationalInduction.lieRangePair jₑ hjₑ Pₑ
  letI : Qₑ.Presentation := RationalInduction.lieRangePresentation jₑ hjₑ Pₑ
  have hiₑ : (qₑ).incl.comp Qₑ.inclusion = (Pₑ).inclusion :=
    RationalInduction.lieRangePair_inclusion jₑ hjₑ («P» := Pₑ) (P₀ := Pₑ) rfl
  have haₑ : ((qₑ).incl.toLinearMap.rTensor _).comp Qₑ.adjoint.coact =
      (Pₑ).adjoint.coact.comp (qₑ).incl.toLinearMap :=
    RationalInduction.lieRangePair_adjoint jₑ hjₑ («P» := Pₑ) (P₀ := Pₑ)
      (centralCut_identity_coaction (Pₑ).adjoint).symm
  have hsₑ : Function.Surjective (qₑ).incl := fun x ↦ ⟨⟨x, x, rfl⟩, rfl⟩
  have hE := originalGradedLevi_preservesBracket k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
  have hQe := productPairCoordinates_preservesBracket (Qᵢ).ambientPair Pₑ (Qᵢ).ambient_preservesBracket hE
  let Q₁ := productPairCoordinates (Qᵢ).ambientPair Pₑ
  let Wₑ := (Representations.restrictLieFunctor qₑ.incl hiₑ haₑ).obj Vₑ
  let Z₁ := productParabolicCoefficient (Qᵢ).q qₑ (Qᵢ).parabolicPair Qₑ
    (centralCut_fineProduct_separate μ) ((Qᵢ).normalizedParabolic M) Wₑ
  let q₁ := ((Qᵢ).q.incl.prodMap qₑ.incl).range
  let K₁ := productParabolicPair (Qᵢ).q qₑ (Qᵢ).parabolicPair Qₑ
  have eC := centralCut_whole_second μ hμ hcentral M Vₑ s₁ hs₁ qₑ Qₑ hiₑ haₑ hsₑ hQe
  have eCoind : Nonempty (RationalCoinduction.coinduced.{0,0,0} («P» := Q₁) q₁ Z₁ hQe ≅
      T'.functor.obj (R'.normalizedCoinductionFunctor.obj W)) := by
    have hi₁ := productParabolicPair_inclusion (Qᵢ).q qₑ (Qᵢ).parabolicPair Qₑ
      (Qᵢ).ambientPair Pₑ (Qᵢ).parabolic_inclusion hiₑ
    have ha₁ := centralCut_productParabolic_adjoint (Qᵢ).q qₑ (Qᵢ).ambientPair Pₑ
        (Qᵢ).parabolicPair Qₑ (centralCut_fineProduct_separate μ) (Qᵢ).parabolic_adjoint haₑ
    let E₀ := zeroFactorProductLieEquiv c
    let φ := centralCut_fineAmbientCoordinate μ hμ
    let Eb := productParabolicEquiv (Qᵢ).q qₑ
    let f := (LieHom.id : (Qᵢ).q →ₗ⁅ℂ⁆ (Qᵢ).q).prodMap qₑ.incl
    have hf : Function.Bijective f := by
      constructor
      · intro x y hxy
        have hfst := congrArg Prod.fst hxy
        have hsnd := congrArg Prod.snd hxy
        exact Prod.ext hfst (Subtype.ext hsnd)
      · intro x
        exact ⟨(x.1, Classical.choose (hsₑ x.2)), Prod.ext rfl (Classical.choose_spec (hsₑ x.2))⟩
    let j₁ : q₁ ≃ₗ⁅ℂ⁆ R'.parabolic := (Eb.symm.trans (LieEquiv.ofBijective f hf)).trans
      ((centralContentIntermediate_relativeParabolicEquiv μ hμ).trans
        (centralCut_regradeParabolic (Nmc).parabolic_eq.symm))
    have hj (x : q₁) : R'.parabolic.incl (j₁ x) = E₀ (q₁.incl x) := by
      change E₀ ((Eb.symm x).1.val, (Eb.symm x).2.val) = E₀ x.val
      exact congrArg E₀ (congrArg Subtype.val (Eb.apply_symm_apply x))
    have hTensor := centralCut_intermediate_actions μ hμ hcentral hc M Vₑ
    let T := Classical.choose hTensor
    have hT := (Classical.choose_spec hTensor).1
    have hPointT := (Classical.choose_spec hTensor).2
    have hi := @centralCut_fineAmbientTransport_inclusion n μ hμ hcentral hc
    have ha := @centralCut_fineAmbientTransport_adjoint n μ hμ hcentral hc
    proof_checkpoint "applying transport to the central cut"
    have hPartial := @centralCut_transport_coinduction
      _ _ _ _ _ _ _ _ _ _ _ _
      (Nmc).relative.parabolic q₁ (Nmc).relative.ambientPair _
      (productPairCoordinates (Qᵢ).ambientPair Pₑ) _ (Nmc).relative.parabolicPair _ K₁ _
      R'.ambient_bracket hQe R'.parabolic_adjoint ha₁ R'.parabolic_inclusion hi₁
      (centralCut_fineProduct_separate μ) (centralCut_fineAmbientCoordinate μ hμ) (zeroFactorProductLieEquiv c)
    proof_checkpoint "checking coordinate inclusion"
    have hTransport := hPartial hi ha
      j₁ hj (R'.normalizedInflationFunctor.obj W) Z₁ T
    proof_checkpoint "central cut Lie action"
    refine hTransport ?_ ?_
    · refine centralCut_lie_test
        (A := compactLeviCoordinateAlgebra r (signedContent η))
        (B := compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr))
        (D := W.V) (Qᵢ).q qₑ (Qᵢ).parabolicPair Qₑ (centralCut_fineProduct_separate μ)
        ((Qᵢ).normalizedParabolic M) Wₑ T
        (fun a ↦ (R'.normalizedInflationFunctor.obj W).action (j₁ a)) ?_
      intro x y v w
      let z := j₁ (Eb (x, y))
      have hz : R'.parabolic.incl z = E₀ (x.val, y.val) := hj _
      have hz' := centralCut_projection_and_trace μ hμ hcentral hc x y.val z hz
      have hw := (hT ((Qᵢ).projection x) y.val v w).trans
        (congrArg (fun t ↦ W.action t (T (v ⊗ₜ[ℂ] w))) hz'.1.symm)
      proof_checkpoint "applying the twisted differential"
      exact (centralCut_twisted_action T v w
        (normalized_first_differential (Qᵢ) M x v) hw hz'.2).trans
        (relative_twisted_differential R' W z (T (v ⊗ₜ[ℂ] w))).symm
    · proof_checkpoint "central cut compact action"
      intro p
      let p₀ := p.comp φ.toBialgHom.toAlgHom
      refine centralCut_point_test
        (A := compactLeviCoordinateAlgebra r (signedContent η))
        (B := compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr))
        (D := W.V) (Qᵢ).q qₑ (Qᵢ).parabolicPair Qₑ (centralCut_fineProduct_separate μ)
        ((Qᵢ).normalizedParabolic M) Wₑ T Vₑ.coaction
        (Representations.inflate_coaction qₑ.incl hiₑ haₑ Vₑ) p
        (atPoint p₀ (R'.normalizedInflationFunctor.obj W).coaction) ?_
      intro v w
      let A₁ := compactLeviCoordinateAlgebra r (signedContent η)
      let A₂ := compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
      let p₁ := p.comp (productCoordinateInl A₁ A₂).toAlgHom
      let p₂ := p.comp (productCoordinateInr A₁ A₂).toAlgHom
      have hp₁ : p₀.comp (centralContentIntermediate_fineCompactMap μ hμ).toAlgHom = p₁ :=
        (hPointT p).1
      have hpW : atPoint p₀ W.coaction (T (v ⊗ₜ[ℂ] w)) =
          T (atPoint p₁ M.coaction v ⊗ₜ[ℂ] atPoint p₂ Vₑ.coaction w) := (hPointT p).2 v w
      proof_checkpoint "compact character of the second factor"
      have hcharacter := DFunLike.congr_fun hp₁ (Qᵢ).determinantCharacter
      exact (centralCut_twisted_compact T (normalized_first_points (Qᵢ) M p₁ v)
        hpW hcharacter).trans (centralContentIntermediate_normalizedInflation_atPoint
          μ hμ hc hcentral W p₀ (T (v ⊗ₜ[ℂ] w))).symm
  exact ⟨Classical.choice eC ≪≫ Classical.choice eCoind⟩

end InducingProduct
end IntermediateSelection
end ClassicalFPP.SectionFour
