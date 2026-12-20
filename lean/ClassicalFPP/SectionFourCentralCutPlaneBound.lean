import ClassicalFPP.SectionFourCentralCutPlaneTensor

/-! The plane estimate obtained by restricting the normalized fine character to the central cut. -/

noncomputable section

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

variable {V : Type} [AddCommGroup V] [Module ℂ V] {X : HCModule (originalSymplecticCartanPair n) V}
variable (Zc : CorrespondingLeviDatum (centralContentBottomLayerCartan n μ hμ hc) X
  (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
  (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
variable (L : CentralContentSelectedFactors μ hμ hc Zc)

local notation "axes" => zeroContentProductAxes c
local notation "cz" => c ∘ (axes).symm ∘ Sum.inr
local notation "Y" => zeroGradeHCModule cz (zeroContentProductAxes_zero_grading c) L.W L.W_harishChandra
local notation "k" => (nonzeroContentIndexSet c).card
local notation "Pₑ" => originalGradedLeviPair k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
local notation "intermediateProductEquiv" => centralContentIntermediate_productEquivalence μ hμ


set_option allowUnsafeReducibility true in
attribute [local irreducible] RationalAdjunction.module PairModule.zuckermanFunctor
  PairModule.zuckermanDerived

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

private theorem centralCut_identity_coaction {A U : Type}
    [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup U] [Module ℂ U]
    (a : TauCeti.Comodule ℂ A U) :
    a.coact.comp LinearMap.id =
      (TensorProduct.map (LinearMap.id : Module.End ℂ U)
        (LinearMap.id : Module.End ℂ A)).comp a.coact := by
  rw [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp]

-- This comparison only uses the ambient equivalence, its restriction
-- to the parabolic, and the intertwiner on the inducing coefficient.
set_option maxHeartbeats 1000000 in
private theorem centralCut_transport_coinduction {A B g h : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)
    (P₁ : AlgebraicPair A g) (P₂ : AlgebraicPair B h)
    (K₁ : AlgebraicPair A p) (K₂ : AlgebraicPair B q)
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
    (U : PairModule.{0} K₁) (Z : PairModule.{0} K₂) (T : Z.V ≃ₗ[ℂ] U.V)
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
  let L₁ := PairModule.restrictLieFunctor p.incl hi₁ ha₁
  let L₂ := PairModule.restrictLieFunctor q.incl hi₂ ha₂
  have hL : F.inverse ⋙ L₁ ≅ L₂ ⋙ J.inverse := by
    refine NatIso.ofComponents (fun X ↦ ?_) ?_
    · refine PairModule.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ⟨?_, ?_⟩
      · intro x v
        change X.action (e.symm (p.incl x)) v = X.action (q.incl (j.symm x)) v
        have he := hj (j.symm x)
        rw [LieEquiv.apply_symm_apply] at he
        rw [he, LieEquiv.symm_apply_apply]
      · exact centralCut_identity_coaction
          (corestrictRationalComodule φ.symm.toBialgHom.toCoalgHom X.coaction)
    · intro X₁ X₂ f
      exact PairModule.hom_ext rfl
  have hZ : Z ≅ J.functor.obj U := by
    refine PairModule.isoOfLinearEquiv T ⟨hLie, ?_⟩
    symm
    refine colinear_of_algebraicPoints hB («c» := Z.coaction)
      (d := (J.functor.obj U).coaction) T.toLinearMap ?_
    intro b v
    exact (hPoint b v).trans
      (pairCoordinate_corestrict_atPoint φ.toBialgHom U.coaction b (T v)).symm
  exact centralCut_right_adjoint F J
    (lieCoinductionAdjunction p P₁ K₁ hb₁ ha₁ hi₁)
    (lieCoinductionAdjunction q P₂ K₂ hb₂ ha₂ hi₂) hL U Z hZ


private theorem centralCut_twisted_action {V W U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (T : V ⊗[ℂ] W ≃ₗ[ℂ] U) (v : V) (w : W)
    {v' v₁ : V} {w' : W} {a b : ℂ} {z : U}
    (hv : v₁ = v' + a • v) (he : T (v' ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] w') = z) (hab : b = a) :
    T (v₁ ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] w') = z + b • T (v ⊗ₜ[ℂ] w) := by
  rw [hv, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', add_right_comm,
    map_add, he, map_smul, hab]

private theorem centralCut_twisted_compact {V W U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (T : V ⊗[ℂ] W ≃ₗ[ℂ] U) {v v' : V} {w : W} {a b : ℂ} {z : U}
    (hv : v' = a • v) (he : z = T (v ⊗ₜ[ℂ] w)) (hab : b = a) :
    T (v' ⊗ₜ[ℂ] w) = b • z := by
  rw [hv, ← TensorProduct.smul_tmul', map_smul, hab, he]

-- The relative normalized coinduction is the product coinduction.
private def centralCut_regradeParabolic {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {p q : LieSubalgebra ℂ g} (h : p = q) : p ≃ₗ⁅ℂ⁆ q :=
  LieEquiv.ofEq p q (congrArg (fun a : LieSubalgebra ℂ g ↦ (a : Set g)) h)

-- Only the action of the grading element is needed from the selected module.
set_option maxHeartbeats 3200000 in
private theorem centralCut_whole_second
    (M : PairModule.{0} (Qᵢ).leviPair) (Vₑ : PairModule.{0} Pₑ) (s₁ : ℂ)
    (hs₁ : ∀ v : M.V, ((Qᵢ).normalizedParabolic M).action
      (LieSubalgebra.inclusion (Qᵢ).levi_le_parabolic (Qᵢ).gradingInLevi) v = s₁ • v)
    (qₑ : LieSubalgebra ℂ (originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)))
    (Qₑ : AlgebraicPair (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra k
      (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)) qₑ)
    (hiₑ : qₑ.incl.comp Qₑ.inclusion = (Pₑ).inclusion)
    (haₑ : (qₑ.incl.toLinearMap.rTensor _).comp Qₑ.adjoint.coact =
      (Pₑ).adjoint.coact.comp qₑ.incl.toLinearMap)
    (hsₑ : Function.Surjective qₑ.incl)
    (hQe : EnvelopingCoaction.PreservesBracket (productAlgebraicPair (Qᵢ).ambientPair Pₑ).adjoint) :
    let Q₁ := productAlgebraicPair (Qᵢ).ambientPair Pₑ
    let Wₑ := (PairModule.restrictLieFunctor qₑ.incl hiₑ haₑ).obj Vₑ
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
private theorem centralCut_lie_test
    {A B g h D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [AddCommGroup D] [Module ℂ D]
    (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)
    (P₁ : AlgebraicPair (ℂ ⊗[ℝ] A) p) (P₂ : AlgebraicPair (ℂ ⊗[ℝ] B) q)
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (Z : PairModule.{0} P₁) (W : PairModule.{0} P₂) (T : Z.V ⊗[ℂ] W.V ≃ₗ[ℂ] D)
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
private theorem centralCut_projection_and_trace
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

set_option maxHeartbeats 3200000 in
private theorem centralCut_product_coinduced
    (M : PairModule.{0} (Qᵢ).leviPair) (Vₑ : PairModule.{0} Pₑ) (s₁ : ℂ)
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
  have hiₑ : (qₑ).incl.comp Qₑ.inclusion = (Pₑ).inclusion :=
    RationalInduction.lieRangePair_inclusion jₑ hjₑ («P» := Pₑ) (P₀ := Pₑ) rfl
  have haₑ : ((qₑ).incl.toLinearMap.rTensor _).comp Qₑ.adjoint.coact =
      (Pₑ).adjoint.coact.comp (qₑ).incl.toLinearMap :=
    RationalInduction.lieRangePair_adjoint jₑ hjₑ («P» := Pₑ) (P₀ := Pₑ)
      (centralCut_identity_coaction (Pₑ).adjoint).symm
  have hsₑ : Function.Surjective (qₑ).incl := fun x ↦ ⟨⟨x, x, rfl⟩, rfl⟩
  have hE := originalGradedLevi_preservesBracket k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
  have hQe := productAlgebraicPair_preservesBracket (Qᵢ).ambientPair Pₑ (Qᵢ).ambient_preservesBracket hE
  let Q₁ := productAlgebraicPair (Qᵢ).ambientPair Pₑ
  let Wₑ := (PairModule.restrictLieFunctor qₑ.incl hiₑ haₑ).obj Vₑ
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
    have hTransport := centralCut_transport_coinduction
      (A := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (intermediateValue ∘ signedContent μ))
      (B := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra r (signedContent η) ⊗[ℝ]
        compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)))
      R'.parabolic q₁ R'.ambientPair Q₁ R'.parabolicPair K₁
      R'.ambient_bracket hQe R'.parabolic_adjoint ha₁ R'.parabolic_inclusion hi₁
      (centralCut_fineProduct_separate μ) φ E₀
      (centralCut_fineAmbientTransport_inclusion μ hμ hcentral hc)
      (centralCut_fineAmbientTransport_adjoint μ hμ hcentral hc)
      j₁ hj (R'.normalizedInflationFunctor.obj W) Z₁ T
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
      let W' := (PairModule.restrictLieFunctor R'.projection
        R'.projection_inclusion R'.projection_adjoint).obj W
      have hw := (hT ((Qᵢ).projection x) y.val v w).trans
        (congrArg (fun t ↦ W.action t (T (v ⊗ₜ[ℂ] w))) hz'.1.symm)
      exact (centralCut_twisted_action T v w
        ((Qᵢ).leviDeterminantTwist_apply M.action ((Qᵢ).projection x) v) hw hz'.2).trans
        (pairCharacterTwist_action R'.determinant W' z (T (v ⊗ₜ[ℂ] w))).symm
    · intro p
      let p₀ := p.comp φ.toBialgHom.toAlgHom
      have h : T.toLinearMap.comp (atPoint p Z₁.coaction) =
          (atPoint p₀ (R'.normalizedInflationFunctor.obj W).coaction).comp T.toLinearMap := by
        apply TensorProduct.ext'
        intro v w
        let A₁ := compactLeviCoordinateAlgebra r (signedContent η)
        let A₂ := compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
        let p₁ := p.comp (productCoordinateInl A₁ A₂).toAlgHom
        let p₂ := p.comp (productCoordinateInr A₁ A₂).toAlgHom
        have hp₁ : p₀.comp (centralContentIntermediate_fineCompactMap μ hμ).toAlgHom = p₁ :=
          (hPointT p).1
        have hpW : atPoint p₀ W.coaction (T (v ⊗ₜ[ℂ] w)) =
            T (atPoint p₁ M.coaction v ⊗ₜ[ℂ] atPoint p₂ Vₑ.coaction w) := (hPointT p).2 v w
        refine (congrArg T (productPairTensor_atPoint (A := A₁) (B := A₂)
          (Qᵢ).parabolicPair Qₑ (centralCut_fineProduct_separate μ)
          ((Qᵢ).normalizedParabolic M) Wₑ p v w)).trans ?_
        change T (atPoint p₁ ((Qᵢ).normalizedLevi M).coaction v ⊗ₜ[ℂ]
            atPoint p₂ Vₑ.coaction w) = atPoint p₀ (R'.normalizedInflationFunctor.obj W).coaction
              (T (v ⊗ₜ[ℂ] w))
        have hcharacter := DFunLike.congr_fun hp₁ (Qᵢ).determinantCharacter
        exact (centralCut_twisted_compact T ((Qᵢ).normalizedLevi_atPoint_action M p₁ v)
          hpW hcharacter).trans (centralContentIntermediate_normalizedInflation_atPoint
            μ hμ hc hcentral W p₀ (T (v ⊗ₜ[ℂ] w))).symm
      exact LinearMap.congr_fun h
  exact ⟨Classical.choice eC ≪≫ Classical.choice eCoind⟩

-- Apply the two derived comparisons directly in symplectic coordinates.
private def centralCut_inverse_component {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    {F G : D₁ ⥤ D₂} (e : F ≅ G) (x : D₁) : G.obj x ≅ F.obj x :=
  (e.app x).symm

set_option maxHeartbeats 1500000 in
private def centralCut_pair_component {A B g h : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (K : AlgebraicPair A g) (K' : AlgebraicPair B h)
    {F G : PairModule.{0} K ⥤ PairModule.{0} K'} (e : F ≅ G) (x : PairModule.{0} K) :
    G.obj x ≅ F.obj x :=
  centralCut_inverse_component e x

set_option maxHeartbeats 1050000 in
private def centralCut_relative_component (W : PairModule.{0} (Am).leviPair) :
    let R' := (Nmc).relative
    let r' := productAlgebraicPair_restrictFirst (P).algebraicPair Pₑ (Qᵢ).compactPairRestriction
    let hE := originalGradedLevi_preservesBracket k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
    let Γ' := PairModule.zuckermanDerived
      (productAlgebraicPair_preservesBracket (P).algebraicPair Pₑ (P).preservesBracket hE)
      (productAlgebraicPair_preservesBracket (Qᵢ).ambientPair Pₑ (Qᵢ).ambient_preservesBracket hE)
      r'.coordinate.toCoalgHom.toLinearMap (Qᵢ).degree
    Γ'.obj ((centralCut_fineAmbientEquivalence μ hμ hcentral hc).functor.obj
      (R'.normalizedCoinductionFunctor.obj W)) ≅
    (centralCut_coarseSymplecticProductEquivalence μ).functor.obj
      ((R'.rightInductionFunctor (Ac).levi_preservesBracket R'.degree).obj W) := by
  intro R' r' hE Γ'
  let dₑ := c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr
  let eD := centralCut_relativeDerivedTransport μ hμ hcentral hc (Qᵢ).degree
  let e := @centralCut_pair_component
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (intermediateValue ∘ signedContent μ))
    (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra r ⊗[ℝ] compactLeviCoordinateAlgebra k dₑ))
    (originalGradedLevi n c)
    ((ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) × originalGradedLevi k dₑ)
    _ _ _ _
    (LieSubalgebra.lieRing ℂ _ (originalGradedLevi n c))
    (LieSubalgebra.lieAlgebra ℂ _ (originalGradedLevi n c)) _ _
    R'.ambientPair (productAlgebraicPair (P).algebraicPair Pₑ) _ _ eD
    (R'.normalizedCoinductionFunctor.obj W)
  have hdegree : R'.degree = (Qᵢ).degree := centralContentIntermediate_relative_degree μ hμ hc hcentral
  rw [hdegree]
  exact e

set_option maxHeartbeats 1500000 in
private theorem centralCut_induced_product
    (h23 : Theorem23Statement P)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (Y).IsIrreducible)
    (hδ : (centralWeights).IsLowest (Y).compactAction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) :
    let B := originalContentBottomLayerInput r η hη hcentral Y δ hY hδ hwt
    let M := (B.selectedLevi h23).inducing
    let W := centralCut_intermediateTensor μ hμ hcentral hc M L.Y
    let U := ((Nmc).relative.rightInductionFunctor (Ac).levi_preservesBracket (Nmc).relative.degree).obj W
    Nonempty (productPairTensor (P).algebraicPair Pₑ (centralCut_coarseProduct_separate μ)
      ((Qᵢ).rightCohomologicalInduction (Qᵢ).degree M) L.Y ≅
      (centralCut_coarseSymplecticProductEquivalence μ).functor.obj U) := by
  intro B M W U
  let Vₑ : PairModule.{0} Pₑ := L.Y
  let z : (Qᵢ).q := LieSubalgebra.inclusion (Qᵢ).levi_le_parabolic (Qᵢ).gradingInLevi
  let C₁ := originalContentBottomLayerCartan r η hη hcentral
  let Z := B.selectedLevi h23
  let s₁ := Z.lowestWeight C₁.compactGrading + (Qᵢ).determinantTrace (Qᵢ).gradingInLevi
  have hs₁ (v : M.V) : ((Qᵢ).normalizedParabolic M).action z v = s₁ • v := by
    change ((Qᵢ).normalizedLevi M).action ((Qᵢ).projection z) v = _
    rw [(Qᵢ).projection_levis]
    exact C₁.normalizedLevi_grading_of_occurring_highestWeight M Z.parameter Z.character
      Z.lowestType Z.lowestWeight Z.lowest.2.1 Z.lowest.1 v
  have eC := centralCut_product_coinduced μ hμ hcentral hc M Vₑ s₁ hs₁
  have hE := originalGradedLevi_preservesBracket k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
  have hQe := productAlgebraicPair_preservesBracket (Qᵢ).ambientPair Pₑ (Qᵢ).ambient_preservesBracket hE
  have eΓ := centralCut_derivedZuckermanProduct μ hμ hcentral ((Qᵢ).normalizedCoinduced M) Vₑ
    L.Y_harishChandra.2 (Qᵢ).degree
  let r' := productAlgebraicPair_restrictFirst (P).algebraicPair Pₑ (Qᵢ).compactPairRestriction
  let Γ' := PairModule.zuckermanDerived
    (productAlgebraicPair_preservesBracket (P).algebraicPair Pₑ (P).preservesBracket hE) hQe
      r'.coordinate.toCoalgHom.toLinearMap (Qᵢ).degree
  let eMiddle := centralCut_relative_component μ hμ hcentral hc W
  exact ⟨eΓ ≪≫ Γ'.mapIso (Classical.choice eC) ≪≫ eMiddle⟩

-- Transport by the identity preserves the entire coaction.  Keeping this
-- equality at the level of comodules avoids comparing tensor components.
private theorem centralCut_compose_coactions {A B C U : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup U] [Module ℂ U]
    (φ : A ≃ₐc[ℂ] B) (ψ : B ≃ₐc[ℂ] C) (s : TauCeti.Comodule ℂ A U) :
    let src := corestrictRationalComodule ψ.toBialgHom.toCoalgHom
      (corestrictRationalComodule φ.toBialgHom.toCoalgHom s)
    let tgt := corestrictRationalComodule (φ.trans ψ).toBialgHom.toCoalgHom s
    src = RationalComodule.transport tgt (LinearEquiv.refl ℂ U) := by
  intro src tgt
  have h : src = tgt := corestrictRationalComodule_comp φ.toBialgHom ψ.toBialgHom s
  rw [h]
  apply TauCeti.Comodule.ext
  change tgt.coact = (TensorProduct.map (LinearMap.id : Module.End ℂ U)
    (LinearMap.id : Module.End ℂ C)).comp (tgt.coact.comp LinearMap.id)
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]

private def centralCut_pairIso_of_transport {C h : Type} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing h] [LieAlgebra ℂ h] (K : AlgebraicPair C h) (X Z : PairModule.{0} K)
    (f : X.V ≃ₗ[ℂ] Z.V) (ha : ∀ x v, f (X.action x v) = Z.action x (f v))
    (he : X.coaction = RationalComodule.transport Z.coaction f) : X ≅ Z := by
  refine PairModule.isoOfLinearEquiv f ⟨ha, ?_⟩
  change Z.coaction.coact.comp f.toLinearMap =
    (f.toLinearMap.rTensor C).comp X.coaction.coact
  rw [he]
  letI := Z.coaction
  letI := RationalComodule.transport Z.coaction f
  exact (RationalComodule.transportHom Z.coaction f).map_coact.symm

set_option maxHeartbeats 1250000 in
private def centralCut_compose_zero (U : PairModule.{0} (originalGradedLeviPair n c)) :
    (centralCut_zeroProductEquivalence μ).functor.obj
      ((centralContentCoarse_productEquivalence μ).functor.obj U) ≅
    (centralCut_coarseSymplecticProductEquivalence μ).functor.obj U := by
  let d₀ := c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl
  let h₀' := zeroFirstProductAxes_zero_grading c
  let Φ := compactLeviProductComplexHopfEquiv c (zeroFirstProductAxes c)
    (fun i j h ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs h))
  let Ψ := productCoordinateCongrLeft (compactLeviCoordinateAlgebra r d₀)
    (compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr))
    (zeroGradeCoordinateEquiv d₀ h₀')
  let Aₑ := compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
  let A₀ := compactLeviCoordinateAlgebra r d₀
  let Asp := compactSymplecticCoordinateAlgebra r
  have he := centralCut_compose_coactions (A := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    (B := ℂ ⊗[ℝ] (A₀ ⊗[ℝ] Aₑ)) (C := ℂ ⊗[ℝ] (Asp ⊗[ℝ] Aₑ)) (U := U.V) Φ Ψ U.coaction
  exact centralCut_pairIso_of_transport (C := ℂ ⊗[ℝ] (Asp ⊗[ℝ] Aₑ))
    (productAlgebraicPair (P).algebraicPair Pₑ)
    ((centralCut_zeroProductEquivalence μ).functor.obj
      ((centralContentCoarse_productEquivalence μ).functor.obj U))
    ((centralCut_coarseSymplecticProductEquivalence μ).functor.obj U)
    (LinearEquiv.refl ℂ U.V) (fun _ _ ↦ rfl) he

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

-- It is enough to change zero-grade coordinates on the selected constituent.
set_option maxHeartbeats 1500000 in
private theorem centralCut_coarse_product :
    Nonempty (productPairTensor (P).algebraicPair Pₑ (centralCut_coarseProduct_separate μ)
      (Y).toPairModule L.Y ≅ (centralCut_coarseSymplecticProductEquivalence μ).functor.obj Zc.inducing) := by
  let Vₑ : PairModule.{0} Pₑ := L.Y
  let F := centralContentCoarse_productEquivalence μ
  let d₀ := c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl
  let K₀ := originalGradedLeviPair r d₀
  let e := zeroFirstProductAxes c
  let dₑ := c ∘ e.symm ∘ Sum.inr
  let hsep : ∀ (i : Fin r) (j : Fin k), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)) :=
    fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij)
  let Φ := compactLeviProductComplexHopfEquiv c e hsep
  let Ψ := zeroContentProductComplexHopfEquiv c
  let hprod : AlgebraicPointsSeparate
      (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra r d₀ ⊗[ℝ]
        compactLeviCoordinateAlgebra k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr))) := by
    intro x y h
    apply Φ.symm.injective
    exact compactLeviComplexAlgebraicPointsSeparate n c _ _
      (fun p ↦ h (p.comp Φ.symm.toBialgHom.toAlgHom))
  let Aₑ := compactLeviCoordinateAlgebra k (c ∘ (axes).symm ∘ Sum.inl)
  let A₀ := compactLeviCoordinateAlgebra r cz
  let src := productRationalTensor L.Y.coaction L.W.coaction
  let tgt := corestrictRationalComodule (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    (D := ℂ ⊗[ℝ] (Aₑ ⊗[ℝ] A₀)) Ψ.toBialgHom.toCoalgHom Zc.inducing.coaction
  let j := @TauCeti.Comodule.Hom.toLinearMap ℂ (ℂ ⊗[ℝ] (Aₑ ⊗[ℝ] A₀))
    (L.Y.V ⊗[ℂ] L.W.V) Zc.inducing.V _ _ _ _ _ _ src _ _ tgt L.E
  have hj := @TauCeti.Comodule.Hom.map_coact ℂ (ℂ ⊗[ℝ] (Aₑ ⊗[ℝ] A₀))
    (L.Y.V ⊗[ℂ] L.W.V) Zc.inducing.V _ _ _ _ _ _ src _ _ tgt L.E
  let X₀ := productPairTensor K₀ Pₑ hprod L.W Vₑ
  let D : X₀.V →ₗ[ℂ] (F.functor.obj Zc.inducing).V :=
    j.comp (TensorProduct.comm ℂ L.W.V Vₑ.V).toLinearMap
  have hD : X₀.Intertwines (F.functor.obj Zc.inducing) D := by
    refine ⟨?_, ?_⟩
    · intro x
      let flipTensor := TensorProduct.comm ℂ L.W.V L.Y.V
      have haxis := centralCut_join_swap c (axes) x.2 x.1
      have hpure (v : L.W.V) (w : L.Y.V) :
          D (X₀.action x (v ⊗ₜ[ℂ] w)) = (F.functor.obj Zc.inducing).action x (D (v ⊗ₜ[ℂ] w)) := by
        have hflip := (map_add flipTensor (L.W.action x.1 v ⊗ₜ[ℂ] w)
          (v ⊗ₜ[ℂ] L.Y.action x.2 w)).trans (add_comm _ _)
        have hact := congrArg (fun a ↦ Zc.inducing.action a (j (w ⊗ₜ[ℂ] v))) haxis
        exact (congrArg j hflip).trans ((L.E_lie x.2 x.1 w v).trans hact.symm)
      have hd : D.comp (X₀.action x) = (F.functor.obj Zc.inducing).action x ∘ₗ D :=
        TensorProduct.ext' (M := L.W.V) (N := L.Y.V) hpure
      exact LinearMap.congr_fun hd
    · let l := originalCompactProductLeftCoordinate n c e Φ
      let rₑ := originalCompactProductRightCoordinate n c e Φ
      let l' := originalCompactProductLeftCoordinate n c axes Ψ
      let r' := originalCompactProductRightCoordinate n c axes Ψ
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
      exact centralCut_swap_coaction (A := compactLeviCoordinateAlgebra r d₀)
        (B := compactLeviCoordinateAlgebra k dₑ)
        (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
        (U := L.W.V) (V := L.Y.V) (Z := Zc.inducing.V)
        L.W.coaction Vₑ.coaction Zc.inducing.coaction Φ Ψ hleft hright j hj hprod
  let eD := PairModule.isoOfBijective (PairModule.ofMap D hD)
    (L.E_bijective.comp (TensorProduct.comm ℂ L.W.V Vₑ.V).bijective)
  let G := centralCut_zeroProductEquivalence μ
  exact ⟨(centralCut_zeroProductTensorIso μ Vₑ L.W).symm ≪≫
    G.functor.mapIso eD ≪≫ centralCut_compose_zero μ Zc.inducing⟩

end InducingProduct

set_option maxHeartbeats 2300000 in
/-- The selected fine module of the actual central factor, with the
unchanged exterior factor, induces to the selected coarse module in
the relative middle degree. The injection uses the original central
axes. -/
private theorem centralCut_intermediate_inducing_product
    (h23 : Theorem23Statement P)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (Y).IsIrreducible)
    (hδ : (centralWeights).IsLowest (Y).compactAction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) :
    let B := originalContentBottomLayerInput r η hη hcentral Y δ hY hδ hwt
    let M := (B.selectedLevi h23).inducing
    ∃ (W : PairModule.{0} (Am).leviPair) (T : M.V →ₗ[ℂ] W.V),
      Function.Injective T ∧
      (∀ (x : (Qᵢ).l) v, T (M.action x v) = W.action (E (x, 0)) (T v)) ∧
      InLeviAdmissiblePacket Cm (@Sub.sub (Module.Dual ℂ (originalNativeCompactCartan n)) inferInstance α ((Am).rhoU.comp (Cm).includeCompact)) W ∧
      RelativePacketSubquotient Nmc Cc (@Sub.sub (Module.Dual ℂ (originalNativeCompactCartan n)) inferInstance α ((Ac).rhoU.comp (Cc).includeCompact)) W Zc.inducing := by
  intro B M
  let Vₑ : PairModule.{0} Pₑ := L.Y
  let W := centralCut_intermediateTensor μ hμ hcentral hc M Vₑ
  have hTensor := centralCut_intermediate_actions μ hμ hcentral hc M Vₑ
  let T := Classical.choose hTensor
  have hT := (Classical.choose_spec hTensor).1
  letI : Nontrivial Vₑ.V := L.Y_irreducible.1
  have hu := exists_ne (0 : Vₑ.V)
  have hIn := centralCut_tensor_inclusion M.action Vₑ.action W.action (E) T
    (map_zero Vₑ.action) hT (Classical.choose hu) (Classical.choose_spec hu)
  refine ⟨W, Classical.choose hIn, (Classical.choose_spec hIn).1, (Classical.choose_spec hIn).2,
    centralCut_intermediate_lowest μ hμ hcentral hc Zc L h23 δ hY hδ hwt, ?_⟩
  refine ⟨?_, Zc.lowestType, Zc.lowestWeight, Zc.lowest.1, Zc.lowest.2.1, Zc.levi_lambda⟩
  let A := (Qᵢ).rightCohomologicalInduction (Qᵢ).degree M
  let U := ((Nmc).relative.rightInductionFunctor (Ac).levi_preservesBracket (Nmc).relative.degree).obj W
  let F := centralCut_coarseSymplecticProductEquivalence μ
  let eI := Classical.choice (centralCut_induced_product μ hμ hcentral hc Zc L h23 δ hY hδ hwt)
  let eC := Classical.choice (centralCut_coarse_product μ hμ hc Zc L)
  let R := (B.selectedLevi h23).realization
  have h₁ : SectionThree.IsPairSubquotient (Y).toPairModule A :=
    ⟨R.source, R.inclusion, R.quotient, R.injective, R.surjective⟩
  have h₂ : SectionThree.IsPairSubquotient Vₑ Vₑ :=
    ⟨Vₑ, 𝟙 Vₑ, 𝟙 Vₑ, PairModule.injective_of_mono (𝟙 Vₑ), PairModule.surjective_of_epi (𝟙 Vₑ)⟩
  exact productPairTensor_isPairSubquotient_of_equiv (P).algebraicPair Pₑ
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
set_option maxHeartbeats 1500000 in
/-- The actual central fine inducing module has the restriction of the
original ambient fine character. The intermediate coarsening leaves the
central grading unchanged. -/
theorem centralCut_selected_fine_character
    (h23a : Theorem23Statement Pa) (h23p : Theorem23PacketStagesStatement Pa)
    (h23 : Theorem23Statement P)
    (δa : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδa : (Da).IsLowest X.compactAction δa) (hwta : (Da).IsHighestWeight δa ωμ)
    (Zf : CorrespondingLeviDatum Cf X ωμ α)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (Y).IsIrreducible)
    (hδ : (centralWeights).IsLowest (Y).compactAction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) :
    let B := originalContentBottomLayerInput r η hη hcentral Y δ hY hδ hwt
    (Qᵢ).HasLeviInfinitesimalCharacter (B.selectedLevi h23).inducing
      (zeroFactorFullParameter c Zf.parameter) := by
  intro B
  let M := (B.selectedLevi h23).inducing
  let J := contentTransformBottomLayerInput n μ hμ intermediateValue centralContentIntermediateValue_monotone
    centralContentIntermediateValue_odd hm X δa hX hδa hwta
  let Zm := J.selectedLevi h23a
  have hIntermediateInducing :=
    centralCut_intermediate_inducing_product μ hμ hcentral hc Zc L h23 δ hY hδ hwt
  obtain ⟨W, T, hT, hLie, hW, hSub⟩ := hIntermediateInducing
  have hRelativeInducing := selectedFine_iso_relative_inducing h23p Nmc δa hX hδa hwta
    (contentTransformBottomCartan_isLambdaA n μ hμ intermediateValue centralContentIntermediateValue_monotone
      centralContentIntermediateValue_odd hm)
    (contentTransformBottomCartan_contains n μ hμ intermediateValue centralContentIntermediateValue_monotone
      centralContentIntermediateValue_odd hm)
    (contentTransformBottomCartan_contains n μ hμ centralContentValue centralContentValue_monotone
      centralContentValue_odd hc) Zm Zc W hW hSub
  obtain ⟨e⟩ := hRelativeInducing
  let R := PairModule.linearMap e.inv
  have hR : Function.Injective R := PairModule.injective_of_mono e.inv
  let U := R.comp T
  have hU (x : (Qᵢ).l) (v : M.V) : U (M.action x v) = Zm.inducing.action (E (x, 0)) (U v) := by
    exact (congrArg R (hLie x v)).trans
      ((PairModule.morphism_intertwines e.inv).1 (E (x, 0)) (T v))
  let ψ := @Sub.sub (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
    (@Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance Zf.parameter (Af).rhoU)
    (Am).rhoU
  have hZm : (Am).HasLeviInfinitesimalCharacter Zm.inducing ψ :=
    contentTransform_selected_character_common_ambient n μ hμ hf intermediateValue
      centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm
      h23p δa hX hδa hwta Zf Zm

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
    (γ : PairModule.{0} J.cartanPair)
    (hγ : OrdinaryInduction.IsFineAt γ ((centralGeometry).lambda - (centralGeometry).rhoU))
    (ν : Module.Dual ℂ (centralGeometry).splitSpace)
    (M : PairModule.{0} (Q).leviPair) (x : M.V) (hx : x ≠ 0)
    (q : J.data.innerPrincipal γ ν ⟶ M) (hq : Function.Surjective (PairModule.linearMap q))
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
  OrdinaryInduction.NormalizedData.parameterFunctor BottomLayerInput.selectedLevi

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency true in
/-- Applying the real SR--V realization to the selected central module gives
an ordinary quotient and a plane bound at one and the same parameter. The
stages comparison is used only for the character of the selected fine Levi. -/
theorem centralCut_bounded_plane_datum_of_srv
    (hf : signedContent μ ≠ 0)
    (h23 : Theorem23Statement (P))
    (hSRV : (I).RealLanglandsRealizationStatement)
    (hclass : ∀ J : OrdinaryInduction.SRV.InductionGeometry (centralGeometry) (O) (commonCompact),
      OrdinaryInduction.SRV.InductionGeometry.LinearDiscreteSeriesClassificationStatement
        (O₀ := centralOriginalOrdinaryCompactCoordinateAlgebra s hs) (Fib) J)
    {V : Type} [AddCommGroup V] [Module ℂ V] (Y : HCModule (P) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : Y.IsIrreducible)
    (hδ : (centralWeights).IsLowest Y.compactAction δ)
    (hwt : (centralWeights).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ ((η) i : ℂ))))
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : Y.HasInfinitesimalCharacter ((originalLowestPositiveCartan r (η) (hη)).centralCharacter ψ))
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
      ∃ (Z : PairModule.{0} J.leviPair) (S : Finset (centralOrdinaryLineIndices (n := r) s))
        (ν : Module.Dual ℂ (centralGeometry).splitSpace),
        S.card = j ∧ J.IsDominant ν ∧
        (∀ (H : (centralGeometry).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
          H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0) ∧
        Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
          (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (PL) (C₀))
          (C₀).compact (centralOrdinarySubsetSign s hs S)) ∧
        OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y.toPairModule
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
  have bound {U : PairModule.{0} (Q).leviPair}
      (p : J.data.innerPrincipal γ ν ⟶ U) (hp' : Function.Surjective (PairModule.linearMap p))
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
