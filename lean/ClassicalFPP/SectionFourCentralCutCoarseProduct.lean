import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CoordinateCompositionIso
import ClassicalFPP.SectionFourProposition45Auxiliary
import ClassicalFPP.SectionFourCentralCutProductTransport
import AlgebraicFPP.Symplectic.InverseCoordinateCoaction
import ClassicalFPP.LieRestrictionTensor
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralCutPlaneTensor

/-! The plane estimate obtained by restricting the normalized fine character to the central cut. -/

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false
set_option Elab.async false
set_option pp.maxSteps 1500
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.RationalCoinduction
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

namespace ClassicalFPP.SectionFour

private theorem coarse_coordinate_equation {A U V : Type}
    [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (D : U →ₗ[ℂ] V) {s s' : TauCeti.Comodule ℂ A U} {t t' : TauCeti.Comodule ℂ A V}
    (ht : t = t') (hs : s = s') (he : t'.coact ∘ₗ D = D.rTensor A ∘ₗ s'.coact) :
    t.coact ∘ₗ D = D.rTensor A ∘ₗ s.coact := by
  subst s'
  subst t'
  exact he

private theorem coarse_product_coaction {r p q : ℕ}
    (d : Fin r → ℝ) (e : Fin r ≃ Fin p ⊕ Fin q)
    (hd : ∀ (i : Fin p) (j : Fin q), d (e.symm (.inl i)) ≠ d (e.symm (.inr j)))
    (ha : ∀ (i : Fin p) (j : Fin q), |d (e.symm (.inl i))| ≠ |d (e.symm (.inr j))|)
    (X : Representations.{0} (originalGradedLeviPair r d)) :
    ((originalGradedLeviProductEquivalence d e hd ha).functor.obj X).coaction =
      corestrictRationalComodule (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r d)
        (D := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
          compactLeviCoordinateAlgebra q (d ∘ e.symm ∘ Sum.inr)))
        (compactLeviProductComplexHopfEquiv d e hd).toBialgHom.toCoalgHom X.coaction := by
  unfold originalGradedLeviProductEquivalence
  exact pairCoordinateEquivalenceOfIso_coaction _ _ _ _ _ _ _ X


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

open private centralCut_zeroProduct_separate centralCut_zeroProduct_inclusion
  centralCut_zeroProduct_adjoint centralCut_coarseTransport_inclusion
  centralCut_coarseTransport_adjoint from ClassicalFPP.SectionFourCentralCutRelative


set_option maxHeartbeats 1100000 in
private def centralCut_compose_zero (U : Representations.{0} (originalGradedLeviPair n c)) :
    (centralCut_zeroProductEquivalence μ).functor.obj
      ((centralContentCoarse_productEquivalence μ).functor.obj U) ≅
    (centralCut_coarseSymplecticProductEquivalence μ).functor.obj U :=
  let e := zeroFirstProductAxes c
  let d₀ := c ∘ e.symm ∘ Sum.inl
  let dₑ := c ∘ e.symm ∘ Sum.inr
  let hsep : ∀ (i : Fin r) (j : Fin k), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)) :=
    fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij)
  pairCoordinateCompositionIso (originalGradedLeviPair n c)
    (productPairCoordinates (originalGradedLeviPair r d₀) Pₑ)
    (productPairCoordinates (P).pairCoordinates Pₑ)
    (centralCut_zeroProduct_separate μ) (centralCut_coarseProduct_separate μ)
    (compactLeviProductComplexHopfEquiv c e hsep)
    (productCoordinateCongrLeft (compactLeviCoordinateAlgebra r d₀)
      (compactLeviCoordinateAlgebra k dₑ)
      (zeroGradeCoordinateEquiv d₀ (zeroFirstProductAxes_zero_grading c)))
    (contentLeviProductLieEquiv c e (zeroFirstProductAxes_abs_disjoint c))
    (firstProductLieEquiv (T := originalGradedLevi k dₑ)
      (zeroGradeLieEquiv d₀ (zeroFirstProductAxes_zero_grading c)))
    (fun a ↦ originalGradedLevi_product_inclusion c e hsep a)
    (fun a z ↦ originalGradedLevi_product_adjoint_atPoint c e hsep (WithConv.toConv a) z)
    (centralCut_zeroProduct_inclusion μ) (centralCut_zeroProduct_adjoint μ)
    (centralCut_coarseTransport_inclusion μ) (centralCut_coarseTransport_adjoint μ) U

-- Interchanging the two factors identifies the coactions precisely when
-- their coordinate inclusions agree after the same interchange.
set_option maxHeartbeats 850000 in
private theorem centralCut_swap_coaction {A B C U V Z : Type}
    [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z]
    (u : RationalRepresentation A U) (v : RationalRepresentation B V)
    (w : TauCeti.Comodule ℂ C Z)
    (Φ : C ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A ⊗[ℝ] B))) (Ψ : C ≃ₐc[ℂ] (ℂ ⊗[ℝ] (B ⊗[ℝ] A)))
    (hleft : (Φ.symm.toBialgHom.comp (productCoordinateInl A B)).toAlgHom =
      (Ψ.symm.toBialgHom.comp (productCoordinateInr B A)).toAlgHom)
    (hright : (Φ.symm.toBialgHom.comp (productCoordinateInr A B)).toAlgHom =
      (Ψ.symm.toBialgHom.comp (productCoordinateInl B A)).toAlgHom)
    (j : V ⊗[ℂ] U →ₗ[ℂ] Z)
    (hj : j.rTensor (ℂ ⊗[ℝ] (B ⊗[ℝ] A)) ∘ₗ (productRationalTensor v u).coact =
      (corestrictRationalComodule (C := C) (D := ℂ ⊗[ℝ] (B ⊗[ℝ] A))
        Ψ.toBialgHom.toCoalgHom w).coact ∘ₗ j)
    (hprod : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B))) :
    let D := j.comp (TensorProduct.comm ℂ U V).toLinearMap
    (corestrictRationalComodule (C := C) (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
      Φ.toBialgHom.toCoalgHom w).coact ∘ₗ D =
      D.rTensor (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) ∘ₗ (productRationalTensor u v).coact := by
  intro D
  symm
  let wΦ := corestrictRationalComodule (C := C) (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
    Φ.toBialgHom.toCoalgHom w
  refine colinear_of_algebraicPoints (B := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) hprod
    («c» := productRationalTensor u v) (d := wΦ) D ?_
  intro p
  let f := p.comp Φ.toBialgHom.toAlgHom
  let p' := f.comp Ψ.symm.toBialgHom.toAlgHom
  have hpoint : p'.comp Ψ.toBialgHom.toAlgHom = f :=
    AlgHom.ext fun x ↦ congrArg f (Ψ.symm_apply_apply x)
  have hp₀ : p.comp (productCoordinateInl A B).toAlgHom =
      p'.comp (productCoordinateInr B A).toAlgHom :=
    calc
      _ = f.comp (Φ.symm.toBialgHom.comp (productCoordinateInl A B)).toAlgHom :=
        AlgHom.ext fun x ↦ congrArg p (Φ.apply_symm_apply _).symm
      _ = _ := congrArg (fun i ↦ f.comp i) hleft
  have hpₑ : p.comp (productCoordinateInr A B).toAlgHom =
      p'.comp (productCoordinateInl B A).toAlgHom :=
    calc
      _ = f.comp (Φ.symm.toBialgHom.comp (productCoordinateInr A B)).toAlgHom :=
        AlgHom.ext fun x ↦ congrArg p (Φ.apply_symm_apply _).symm
      _ = _ := congrArg (fun i ↦ f.comp i) hright
  have he : D.comp (atPoint p (productRationalTensor u v)) = (atPoint p wΦ).comp D := by
    apply TensorProduct.ext'
    intro x y
    have h := atPoint_natural (B := ℂ ⊗[ℝ] (B ⊗[ℝ] A)) p' («c» := productRationalTensor v u)
      (d := corestrictRationalComodule (C := C) (D := ℂ ⊗[ℝ] (B ⊗[ℝ] A))
        Ψ.toBialgHom.toCoalgHom w) j hj (y ⊗ₜ[ℂ] x)
    rw [pairCoordinate_corestrict_atPoint (B := C) (C := ℂ ⊗[ℝ] (B ⊗[ℝ] A))
      Ψ.toBialgHom w p', hpoint, productRationalTensor_atPoint (A₁ := B) (A₂ := A) v u p'] at h
    simp only [LinearMap.comp_apply, D, productRationalTensor_atPoint (A₁ := A) (A₂ := B) u v p,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, hp₀, hpₑ]
    exact h.symm.trans (pairCoordinate_corestrict_atPoint (B := C) (C := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
      Φ.toBialgHom w p (j (y ⊗ₜ[ℂ] x))).symm
  exact LinearMap.congr_fun he

set_option maxHeartbeats 1700000 in
private theorem centralCut_swap_factors
    (hprod : AlgebraicPointsSeparate
      (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra r (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)))) :
    Nonempty (productPairTensor
      (originalGradedLeviPair r (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl)) Pₑ hprod L.W L.Y ≅
      (centralContentCoarse_productEquivalence μ).functor.obj Zc.inducing) := by
  proof_checkpoint "coarse product: let Vₑ : Representations"
  let Vₑ : Representations.{0} Pₑ := L.Y
  let F := centralContentCoarse_productEquivalence μ
  let d₀ := c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl
  let K₀ := originalGradedLeviPair r d₀
  let e := zeroFirstProductAxes c
  let dₑ := c ∘ e.symm ∘ Sum.inr
  let hsep : ∀ (i : Fin r) (j : Fin k), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)) :=
    fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij)
  let Φ := compactLeviProductComplexHopfEquiv c e hsep
  let Ψ := zeroContentProductComplexHopfEquiv c
  let Aₑ := compactLeviCoordinateAlgebra k (c ∘ (axes).symm ∘ Sum.inl)
  let A₀ := compactLeviCoordinateAlgebra r cz
  let src := productRationalTensor L.Y.coaction L.W.coaction
  let tgt := corestrictRationalComodule (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    (D := ℂ ⊗[ℝ] (Aₑ ⊗[ℝ] A₀)) Ψ.toBialgHom.toCoalgHom Zc.inducing.coaction
  let j := @TauCeti.Comodule.Hom.toLinearMap ℂ (ℂ ⊗[ℝ] (Aₑ ⊗[ℝ] A₀))
    (L.Y.V ⊗[ℂ] L.W.V) Zc.inducing.V _ _ _ _ _ _ src _ _ tgt L.E
  have hj := @TauCeti.Comodule.Hom.map_coact ℂ (ℂ ⊗[ℝ] (Aₑ ⊗[ℝ] A₀))
    (L.Y.V ⊗[ℂ] L.W.V) Zc.inducing.V _ _ _ _ _ _ src _ _ tgt L.E
  proof_checkpoint "coarse product: let X₀ := productPairTensor"
  let X₀ := productPairTensor K₀ Pₑ hprod L.W Vₑ
  let D : X₀.V →ₗ[ℂ] (F.functor.obj Zc.inducing).V :=
    j.comp (TensorProduct.comm ℂ L.W.V Vₑ.V).toLinearMap
  proof_checkpoint "coarse product: have hD : X₀.Intertwines"
  have hD : X₀.Intertwines (F.functor.obj Zc.inducing) D := by
    refine ⟨?_, ?_⟩
    · intro x
      let flipTensor := TensorProduct.comm ℂ L.W.V L.Y.V
      have haxis := centralCut_join_swap c (axes) x.2 x.1
      proof_checkpoint "coarse product: have hpure (v :"
      have hpure (v : L.W.V) (w : L.Y.V) :
          D (X₀.action x (v ⊗ₜ[ℂ] w)) = (F.functor.obj Zc.inducing).action x (D (v ⊗ₜ[ℂ] w)) := by
        have hflip := (map_add flipTensor (L.W.action x.1 v ⊗ₜ[ℂ] w)
          (v ⊗ₜ[ℂ] L.Y.action x.2 w)).trans (add_comm _ _)
        have hact := congrArg (fun a ↦ Zc.inducing.action a (j (w ⊗ₜ[ℂ] v))) haxis
        exact (congrArg j hflip).trans ((L.E_lie x.2 x.1 w v).trans hact.symm)
      proof_checkpoint "coarse product: have hd : D.comp"
      have hd : D.comp (X₀.action x) = (F.functor.obj Zc.inducing).action x ∘ₗ D :=
        TensorProduct.ext' (M := L.W.V) (N := L.Y.V) hpure
      exact LinearMap.congr_fun hd
    · let l := originalCompactProductLeftCoordinate n c e Φ
      let rₑ := originalCompactProductRightCoordinate n c e Φ
      let l' := originalCompactProductLeftCoordinate n c axes Ψ
      let r' := originalCompactProductRightCoordinate n c axes Ψ
      proof_checkpoint "coarse product: have hΦ :="
      have hΦ := compactLeviProductComplexHopfEquiv_matrix c e hsep
      have hΨ := zeroContentProductComplexHopfEquiv_matrix c
      have hleft : l.toAlgHom = r'.toAlgHom :=
        compactLeviComplexCoordinate_ext r d₀ (S := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
          (f := l.toAlgHom) (g := r'.toAlgHom)
          ((originalCompactProductLeftCoordinate_definingMatrix c e Φ hΦ).trans
            (originalCompactProductRightCoordinate_definingMatrix c axes Ψ hΨ).symm)
      have hright : rₑ.toAlgHom = l'.toAlgHom :=
        compactLeviComplexCoordinate_ext k dₑ (S := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
          (f := rₑ.toAlgHom) (g := l'.toAlgHom)
          ((originalCompactProductRightCoordinate_definingMatrix c e Φ hΦ).trans
            (originalCompactProductLeftCoordinate_definingMatrix c axes Ψ hΨ).symm)
      change (F.functor.obj Zc.inducing).coaction.coact ∘ₗ D =
        D.rTensor _ ∘ₗ X₀.coaction.coact
      proof_checkpoint "coarse product: have hF : (F.functor.obj"
      have hF := coarse_product_coaction c e hsep (zeroFirstProductAxes_abs_disjoint c) Zc.inducing
      proof_checkpoint "coarse product: source coaction"
      have hX₀ := productPairTensor_coaction (A := compactLeviCoordinateAlgebra r d₀)
        (B := compactLeviCoordinateAlgebra k dₑ) K₀ Pₑ hprod L.W Vₑ
      proof_checkpoint "coarse product: specialize the coaction identity"
      refine coarse_coordinate_equation (A := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra r d₀ ⊗[ℝ] compactLeviCoordinateAlgebra k dₑ))
        (U := L.W.V ⊗[ℂ] L.Y.V) (V := Zc.inducing.V) D hF hX₀ ?_
      proof_checkpoint "coarse product: swap the factors"
      exact centralCut_swap_coaction (A := compactLeviCoordinateAlgebra r d₀)
        (B := compactLeviCoordinateAlgebra k dₑ)
        (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
        (U := L.W.V) (V := L.Y.V) (Z := Zc.inducing.V)
        L.W.coaction Vₑ.coaction Zc.inducing.coaction Φ Ψ hleft hright j hj hprod
  proof_checkpoint "coarse product: let eD := Representations.isoOfBijective"
  let eD := Representations.isoOfBijective (Representations.ofMap D hD)
    (L.E_bijective.comp (TensorProduct.comm ℂ L.W.V Vₑ.V).bijective)
  exact ⟨eD⟩

-- It is enough to change zero-grade coordinates on the selected constituent.
set_option maxHeartbeats 1700000 in
theorem centralCut_coarse_product :
    Nonempty (productPairTensor (P).pairCoordinates Pₑ (centralCut_coarseProduct_separate μ)
      (Y).obj L.Y ≅ (centralCut_coarseSymplecticProductEquivalence μ).functor.obj Zc.inducing) := by
  proof_checkpoint "coarse product: let Vₑ : Representations"
  let Vₑ : Representations.{0} Pₑ := L.Y
  have hprod := centralCut_zeroProduct_separate μ
  let eD := Classical.choice (centralCut_swap_factors μ hμ hc Zc L hprod)
  let G := centralCut_zeroProductEquivalence μ
  proof_checkpoint "coarse product: exact ⟨(centralCut_zeroProductTensorIso"
  exact ⟨(centralCut_zeroProductTensorIso μ Vₑ L.W).symm ≪≫
    G.functor.mapIso eD ≪≫ centralCut_compose_zero μ Zc.inducing⟩

end InducingProduct

end IntermediateSelection
end ClassicalFPP.SectionFour
