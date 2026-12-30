import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.InverseCoordinateCoaction
import ClassicalFPP.LieRestrictionTensor
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralCutPlaneTensor

/-! Transport of coinduction and the normalized action on the product parabolic. -/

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

-- A restriction square gives the comparison of the right adjoints.
private theorem centralCut_right_adjoint {D₁ D₂ H₁ H₂ : Type*}
    [Category* D₁] [Category* D₂] [Category* H₁] [Category* H₂]
    (e : D₁ ≌ D₂) (f : H₁ ≌ H₂)
    {j₁ : D₁ ⥤ H₁} {j₂ : D₂ ⥤ H₂} {u₁ : H₁ ⥤ D₁} {u₂ : H₂ ⥤ D₂}
    (a₁ : j₁ ⊣ u₁) (a₂ : j₂ ⊣ u₂)
    (h : e.inverse ⋙ j₁ ≅ j₂ ⋙ f.inverse)
    (x : H₁) (y : H₂) (eZ : y ≅ f.functor.obj x) :
    Nonempty (u₂.obj y ≅ e.functor.obj (u₁.obj x)) := by
  let d := ((e.symm.toAdjunction.comp a₁).ofNatIsoLeft h).rightAdjointUniq
    (a₂.comp f.symm.toAdjunction)
  exact ⟨u₂.mapIso eZ ≪≫ (d.app x).symm⟩

theorem centralCut_identity_coaction {A U : Type}
    [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup U] [Module ℂ U]
    (a : TauCeti.Comodule ℂ A U) :
    a.coact.comp LinearMap.id =
      (TensorProduct.map (LinearMap.id : Module.End ℂ U)
        (LinearMap.id : Module.End ℂ A)).comp a.coact := by
  rw [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp]

-- This comparison only uses the ambient equivalence, its restriction
-- to the parabolic, and the intertwiner on the inducing coefficient.
set_option maxHeartbeats 1000000 in
theorem centralCut_transport_coinduction {A B g h : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)
    (P₁ : GKCoordinates A g) [P₁.Presentation] (P₂ : GKCoordinates B h) [P₂.Presentation]
    (K₁ : GKCoordinates A p) [K₁.Presentation] (K₂ : GKCoordinates B q) [K₂.Presentation]
    (hb₁ : EnvelopingCoaction.PreservesBracket P₁.adjoint)
    (hb₂ : EnvelopingCoaction.PreservesBracket P₂.adjoint)
    (ha₁ : (p.incl.toLinearMap.rTensor A).comp K₁.adjoint.coact =
      P₁.adjoint.coact.comp p.incl.toLinearMap)
    (ha₂ : centralCut_colinear K₂.adjoint P₂.adjoint q.incl.toLinearMap)
    (hi₁ : p.incl.comp K₁.inclusion = P₁.inclusion)
    (hi₂ : q.incl.comp K₂.inclusion = P₂.inclusion)
    (hB : AlgebraicPointsSeparate B) (φ : A ≃ₐc[ℂ] B) (e : h ≃ₗ⁅ℂ⁆ g)
    (hi : ∀ t, e (P₂.inclusion t) = P₁.inclusion (coordinateTangentMap φ.toBialgHom t))
    (ha : ∀ (b : B →ₐ[ℂ] ℂ) (x : h), e (atPoint b P₂.adjoint x) =
      atPoint (b.comp φ.toAlgEquiv.toAlgHom) P₁.adjoint (e x))
    (j : q ≃ₗ⁅ℂ⁆ p) (hj : ∀ x, p.incl (j x) = e (q.incl x))
    (U : Representations.{0} K₁) (Z : Representations.{0} K₂) (T : Z.V ≃ₗ[ℂ] U.V)
    (hLie : ∀ x v, T (Z.action x v) = U.action (j x) (T v))
    (hPoint : ∀ (b : B →ₐ[ℂ] ℂ) v, T (atPoint b Z.coaction v) =
      atPoint (b.comp φ.toBialgHom.toAlgHom) U.coaction (T v)) :
    Nonempty (RationalCoinduction.coinduced.{0,0,0} («P» := P₂) q Z hb₂ ≅
      (pairCoordinateEquivalenceOfIso P₁ P₂ hB φ e hi ha).functor.obj
        (RationalCoinduction.coinduced.{0,0,0} («P» := P₁) p U hb₁)) := by
  have ht (t : AlgebraicGroupLieAlgebra ℂ B) :
      j (K₂.inclusion t) = K₁.inclusion (coordinateTangentMap φ.toBialgHom t) := by
    apply Subtype.ext
    exact (hj _).trans ((congrArg e (LieHom.congr_fun hi₂ t)).trans
      ((hi t).trans (LieHom.congr_fun hi₁ _).symm))
  have hk (b : B →ₐ[ℂ] ℂ) (x : q) :
      j (atPoint b K₂.adjoint x) =
        atPoint (b.comp φ.toAlgEquiv.toAlgHom) K₁.adjoint (j x) := by
    apply Subtype.ext
    exact (hj _).trans ((congrArg e (atPoint_natural b q.incl.toLinearMap ha₂ x).symm).trans
      ((ha b (q.incl x)).trans
        ((congrArg (atPoint (b.comp φ.toAlgEquiv.toAlgHom) P₁.adjoint) (hj x).symm).trans
          (atPoint_natural _ p.incl.toLinearMap ha₁ (j x)))))
  let F := pairCoordinateEquivalenceOfIso P₁ P₂ hB φ e hi ha
  let J := pairCoordinateEquivalenceOfIso K₁ K₂ hB φ j ht hk
  let L₁ := Representations.restrictLieFunctor p.incl hi₁ ha₁
  let L₂ := Representations.restrictLieFunctor q.incl hi₂ ha₂
  have hL : F.inverse ⋙ L₁ ≅ L₂ ⋙ J.inverse := by
    refine NatIso.ofComponents (fun X ↦ ?_) ?_
    · refine Representations.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ⟨?_, ?_⟩
      · intro x v
        change X.action (e.symm (p.incl x)) v = X.action (q.incl (j.symm x)) v
        have he := hj (j.symm x)
        rw [LieEquiv.apply_symm_apply] at he
        rw [he, LieEquiv.symm_apply_apply]
      · have h₁ := Representations.restrictLieFunctor_coaction p.incl hi₁ ha₁ (F.inverse.obj X)
        have h₂ := Representations.restrictLieFunctor_coaction q.incl hi₂ ha₂ X
        have h₃ := pairCoordinateEquivalenceOfIso_inverse_coaction P₁ P₂ hB φ e hi ha X
        have h₄ := pairCoordinateEquivalenceOfIso_inverse_coaction K₁ K₂ hB φ j ht hk (L₂.obj X)
        exact coaction_square_of_eq (V := X.V)
          ((h₄.trans (congrArg (corestrictRationalComodule φ.symm.toBialgHom.toCoalgHom) h₂)).trans
            (h₁.trans h₃).symm)
    · intro X₁ X₂ f
      exact Representations.hom_ext rfl
  have hZ : Z ≅ J.functor.obj U := by
    refine Representations.isoOfLinearEquiv T ⟨hLie, ?_⟩
    symm
    refine colinear_of_algebraicPoints hB («c» := Z.coaction)
      (d := (J.functor.obj U).coaction) T.toLinearMap ?_
    intro b v
    rw [show (J.functor.obj U).coaction = _ from
      pairCoordinateEquivalenceOfIso_coaction K₁ K₂ hB φ j ht hk U]
    exact (hPoint b v).trans
      (pairCoordinate_corestrict_atPoint φ.toBialgHom U.coaction b (T v)).symm
  exact centralCut_right_adjoint F J
    (lieCoinductionAdjunction p P₁ K₁ hb₁ ha₁ hi₁)
    (lieCoinductionAdjunction q P₂ K₂ hb₂ ha₂ hi₂) hL U Z hZ

theorem centralCut_twisted_action {V W U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (T : V ⊗[ℂ] W ≃ₗ[ℂ] U) (v : V) (w : W)
    {v' v₁ : V} {w' : W} {a b : ℂ} {z : U}
    (hv : v₁ = v' + a • v) (he : T (v' ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] w') = z) (hab : b = a) :
    T (v₁ ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] w') = z + b • T (v ⊗ₜ[ℂ] w) := by
  rw [hv, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', add_right_comm,
    map_add, he, map_smul, hab]

theorem centralCut_twisted_compact {V W U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (T : V ⊗[ℂ] W ≃ₗ[ℂ] U) {v v' : V} {w : W} {a b : ℂ} {z : U}
    (hv : v' = a • v) (he : z = T (v ⊗ₜ[ℂ] w)) (hab : b = a) :
    T (v' ⊗ₜ[ℂ] w) = b • z := by
  rw [hv, ← TensorProduct.smul_tmul', map_smul, hab, he]

-- The relative normalized coinduction is the product coinduction.
def centralCut_regradeParabolic {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {p q : LieSubalgebra ℂ g} (h : p = q) : p ≃ₗ⁅ℂ⁆ q :=
  LieEquiv.ofEq p q (congrArg (fun a : LieSubalgebra ℂ g ↦ (a : Set g)) h)

-- Only the action of the grading element is needed from the selected module.
set_option maxHeartbeats 3200000 in
theorem centralCut_whole_second
    (M : Representations.{0} (Qᵢ).leviPair) (Vₑ : Representations.{0} Pₑ) (s₁ : ℂ)
    (hs₁ : ∀ v : M.V, ((Qᵢ).normalizedParabolic M).action
      (LieSubalgebra.inclusion (Qᵢ).levi_le_parabolic (Qᵢ).gradingInLevi) v = s₁ • v)
    (qₑ : LieSubalgebra ℂ (originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)))
    (Qₑ : GKCoordinates (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra k
      (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)) qₑ) [Qₑ.Presentation]
    (hiₑ : qₑ.incl.comp Qₑ.inclusion = (Pₑ).inclusion)
    (haₑ : (qₑ.incl.toLinearMap.rTensor _).comp Qₑ.adjoint.coact =
      (Pₑ).adjoint.coact.comp qₑ.incl.toLinearMap)
    (hsₑ : Function.Surjective qₑ.incl)
    (hQe : EnvelopingCoaction.PreservesBracket (productPairCoordinates (Qᵢ).ambientPair Pₑ).adjoint) :
    let Q₁ := productPairCoordinates (Qᵢ).ambientPair Pₑ
    let Wₑ := (Representations.restrictLieFunctor qₑ.incl hiₑ haₑ).obj Vₑ
    let Z₁ := productParabolicCoefficient (Qᵢ).q qₑ (Qᵢ).parabolicPair Qₑ
      (centralCut_fineProduct_separate μ) ((Qᵢ).normalizedParabolic M) Wₑ
    let q₁ := ((Qᵢ).q.incl.prodMap qₑ.incl).range
    Nonempty (productPairTensor (Qᵢ).ambientPair Pₑ (centralCut_fineProduct_separate μ)
      ((Qᵢ).normalizedCoinduced M) Vₑ ≅
      RationalCoinduction.coinduced.{0,0,0} («P» := Q₁) q₁ Z₁ hQe) := by
  intro Q₁ Wₑ Z₁ q₁
  let z : (Qᵢ).q := LieSubalgebra.inclusion (Qᵢ).levi_le_parabolic (Qᵢ).gradingInLevi
  let C₁ := originalContentBottomLayerCartan r η hη hcentral
  let t := C₁.tangent C₁.compactGrading
  have ht : (Qᵢ).ambientPair.inclusion t = (z : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
    (DFunLike.congr_fun (Qᵢ).levi_inclusion t).symm.trans
      (congrArg Subtype.val C₁.levi_inclusion_tangent_compactGrading)
  have hE := originalGradedLevi_preservesBracket k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
  obtain ⟨J, b, wt, hb⟩ := LieCochain.exists_eigenbasis_of_spectral_part (Qᵢ).gradingAction
    {w : ℂ | w.re < 0} (Qᵢ).oppositeRadical.toSubmodule (Qᵢ).oppositeRadical_eq_gradingPart
  letI : Finite J := Module.Finite.finite_basis b
  letI : Fintype J := Fintype.ofFinite J
  letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  exact exists_productCoinduction_equiv_of_whole_second
    (A := compactLeviCoordinateAlgebra r (signedContent η))
    (B := compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr))
    («I» := J) (Qᵢ).q qₑ
    («P» := (Qᵢ).ambientPair) («Q» := Pₑ) (Pp := (Qᵢ).parabolicPair) (Qq := Qₑ)
    ((Qᵢ).normalizedParabolic M) (Qᵢ).ambient_preservesBracket hE
    (centralCut_fineProduct_separate μ) hQe
    (compactLeviComplexAlgebraicPointsSeparate r (signedContent η))
    (compactLeviComplexAlgebraicPointsSeparate k _) haₑ hiₑ hsₑ Vₑ
    (Qᵢ).isCompl_parabolic_oppositeRadical.symm b wt z (fun i ↦ (hb i).2)
    (fun i ↦ (hb i).1) t ht s₁ hs₁

-- On a product parabolic the Lie intertwining identity can be tested
-- on a pair of Lie algebra elements and a pure tensor.
set_option maxHeartbeats 750000 in
theorem centralCut_lie_test
    {A B g h D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [AddCommGroup D] [Module ℂ D]
    (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)
    (P₁ : GKCoordinates (ℂ ⊗[ℝ] A) p) [P₁.Presentation] (P₂ : GKCoordinates (ℂ ⊗[ℝ] B) q) [P₂.Presentation]
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (Z : Representations.{0} P₁) (W : Representations.{0} P₂) (T : Z.V ⊗[ℂ] W.V ≃ₗ[ℂ] D)
    (ρ : (p.incl.prodMap q.incl).range → Module.End ℂ D)
    (hρ : ∀ (x : p) (y : q) (v : Z.V) (w : W.V),
      T (Z.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] W.action y w) =
        ρ (productParabolicEquiv p q (x, y)) (T (v ⊗ₜ[ℂ] w))) :
    ∀ a v, T ((productParabolicCoefficient p q P₁ P₂ hC Z W).action a v) = ρ a (T v) := by
  let e := productParabolicEquiv p q
  refine e.surjective.forall.mpr ?_
  rintro ⟨x, y⟩
  let V := productPairTensor P₁ P₂ hC Z W
  have he : T.toLinearMap.comp (V.action (e.symm (e (x, y)))) =
      (ρ (e (x, y))).comp T.toLinearMap := by
    rw [e.symm_apply_apply]
    apply TensorProduct.ext'
    intro v w
    exact hρ x y v w
  exact LinearMap.congr_fun he

-- The Levi projection and the two normalization characters are compatible
-- independently of the choice of inducing modules.
set_option maxHeartbeats 1250000 in
theorem centralCut_projection_and_trace
    (x : (Qᵢ).q) (y : originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr))
    (z : (Nmc).relative.parabolic)
    (hz : (Nmc).relative.parabolic.incl z = zeroFactorProductLieEquiv c (x.val, y)) :
    (Nmc).relative.projection z = E ((Qᵢ).projection x, y) ∧
    (Nmc).relative.determinant.differential z = (Qᵢ).determinantTrace ((Qᵢ).projection x) := by
  constructor
  · refine ((Nmc).projection_eq z).trans (Subtype.ext ?_)
    change (originalGradedLeviLinear n (intermediateValue ∘ signedContent μ)
      ((Nmc).relative.parabolic.incl z).val).val = _
    rw [hz]
    exact (centralContentIntermediate_relativeProjection μ hμ x y).trans
      (centralCut_intermediateAxisVal μ hμ hcentral ((Qᵢ).projection x) y)
  · refine ((centralContentIntermediate_determinant_normalization μ hμ hc hcentral).2 z).trans ?_
    apply congrArg (Qᵢ).determinantTrace
    apply congrArg (Qᵢ).projection
    apply Subtype.ext
    change ((zeroFactorProductLieEquiv c).symm ((Nmc).relative.parabolic.incl z)).1 = x.val
    rw [hz, LieEquiv.symm_apply_apply]

end InducingProduct
end IntermediateSelection
end ClassicalFPP.SectionFour
