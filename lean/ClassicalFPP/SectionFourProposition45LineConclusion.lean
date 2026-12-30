import AlgebraicFPP.Symplectic.SupportedQuotient
import ClassicalFPP.SectionFourProposition45LineSetup

/-! The line deformation for the quotient at the origin. -/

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

section Lines

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {m j b : ℕ}
local notation "r" => m + 1
local notation "P₀" => originalSymplecticCartanPair r
local notation "N" => originalZeroFinePrincipalData r
private theorem lineStage_inclusion_comp
    {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (F : C₁ ⥤ C₂)
    {U V W : C₁} (f : U ⟶ W) (t : V ≅ W) {X : C₂} (s : X ≅ F.obj V) :
    (F.map f ≫ (s ≪≫ F.mapIso t).inv) ≫ s.hom = F.map (f ≫ t.inv) := by
  simp only [Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 6200000 in
theorem moving_sign_lines_conclusion_for_quotient
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hlen : r = j + b) (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (hν : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν)
    (hreal : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0)
    {Y : Representations.{0} (P₀).pairCoordinates}
    (hY : Y.IsIrreducible)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδLowest : (originalNativeCompactWeightData r).IsLowest Y.coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight 0 j b i : ℂ))))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (hfixed : ∀ i, let x := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
      0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x))
    (hmoving : ∃ i ∈ zeroSignRayLines ν h, i ∈ S.val) 
    (q₀ : zeroSignOrdinaryRay S ν h 0 ⟶ Y)
    (hq₀ : Function.Surjective (Representations.linearMap q₀)) :
      MovingSignRayConclusion (fun v ↦ zeroSignOrdinaryRay S ν h v.val)
        (fun v ↦ zeroSignOppositeOrdinaryRay S ν h v.val) Y q₀ δ τ := by
  classical
  have hδY : δ.Occurs Y.coaction := hδLowest.1
  let S_pos := fun v : SignDeformationRay ↦ zeroSignOrdinaryRay S ν h v.val
  let S_neg := fun v : SignDeformationRay ↦ zeroSignOppositeOrdinaryRay S ν h v.val
  let claim := MovingSignRayConclusion S_pos S_neg Y q₀ δ τ
  suffices claim from this
  have hcut : ℓ < h := (lt_add_of_pos_right ℓ zero_lt_one).trans hgap
  have hcutPos : 0 < h := hℓ.trans_lt hcut
  have horder (v : SignDeformationRay) := zeroSignRay_signed_order ν h v.val hcutPos v.property
    (fun i ↦ (hfixed i).1)
  let c := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
  have hRefine := zeroPrincipal_signed_order_refines ν hν
  have hCoarseRestriction := zeroSignRestriction_factors_splitCompact c
  obtain ⟨f, hf⟩ := hCoarseRestriction
  let Z₀ := centralSubsetSignModule S.val
  let rayParameter (v : SignDeformationRay) := ν + (v.val : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν h)
  let φ (v : SignDeformationRay) := zeroSignRay_outerExponent h v.val
  have hφ (v : SignDeformationRay) := zeroSignRay_outerExponent_odd h v.val hcutPos
  have hφcoord (v : SignDeformationRay) :=
    zeroSignRay_outerExponent_coordinate ν h v.val hcutPos hν.2 hreal
  let xRay (v : SignDeformationRay) (p : Fin r) :=
    (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate (rayParameter v) p).re
  have hRayReal (v : SignDeformationRay) := zeroSignRay_parameter_real ν h v.val hreal
  have hStages (v : SignDeformationRay) := zeroPrincipalStage_existsIso c f hf hRefine
    (φ v) (hφ v) (rayParameter v) (hφcoord v) Z₀
  let x := zeroPrincipalSplitGrading r
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
  have hx : Function.Injective (w x) := zeroPrincipalSplitGrading_signed_injective
  have hNegWeight (p : Fin r ⊕ Fin r) : w (-x) p = -w x p := by cases p <;> rfl
  have hFineOpposite (p q : Fin r ⊕ Fin r) : w (-x) p < w (-x) q ↔ w x q < w x p := by
    rw [hNegWeight, hNegWeight, neg_lt_neg_iff]
  have hxopp : Function.Injective (w (-x)) := by
    intro a b hab
    rw [hNegWeight, hNegWeight] at hab
    exact hx (neg_injective hab)
  have hInitialFlag (v : SignDeformationRay) := zeroSignFlagPrincipal_initial_iso Z₀ (rayParameter v)
  have hOppositeFlag (v : SignDeformationRay) := zeroSignOppositeParabolicRay_exists_flagIso S ν h v.val
  have hjSign : 0 < j := by
    obtain ⟨i, _, hi⟩ := hmoving
    exact (Finset.card_pos.mpr (show S.val.Nonempty from ⟨i, hi⟩)).trans_eq S.property
  have hj : j ≤ m + 1 := (Nat.le_add_right j b).trans_eq hlen.symm
  have hm := zeroExterior_principalHom_finrank_eq_one (n := m) hj δ hδ S
  have hm₀ : letI := δ.action; letI := (S_pos v₀).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (Fin δ.dim → ℂ) (S_pos v₀).V) = 1 :=
    hm (rayParameter v₀)
  have hSplitDecomposition :=
    zeroPrincipalStage_tempered_decomposition c f hf S.val hRefine
  choose eStage heStage using hStages
  let OL := lemma47SplitNormalizedData c
  let CL := zeroPrincipalStageCoefficient c f hf Z₀
  let χL (v : SignDeformationRay) := zeroPrincipalStageParameter c (φ v)
  let ML := zeroPrincipalStageNormalizedData c f hf
  let ξL := zeroPrincipalStageZeroCharacter c f hf
  have hML := zeroPrincipalStage_levi_preservesBracket c
  let eIn := ML.parameterEvaluation hML ξL Z₀
  let evOut (v : SignDeformationRay) := OL.parameterEvaluation (P₀).preservesBracket (χL v) CL
  let F_pos (v : SignDeformationRay) := OL.parameterFunctor (χL v) (P₀).preservesBracket
  refine (split_summand_for_quotient c CL hSplitDecomposition
    (χL v₀) (eStage v₀) q₀ hq₀ hY).elim fun l hl ↦ ?_
  refine hl.elim fun U hU₀ ↦ ?_
  refine hU₀.elim fun bicone hb ↦ ?_
  refine hb.elim fun eU he ↦ ?_
  have hU := he.1
  have hsurj := he.2
  letI (v : SignDeformationRay) : (F_pos v).Additive :=
    OrdinaryInduction.NormalizedData.instAdditiveRepresentationsParameterFunctor OL (χL v) (P₀).preservesBracket
  let b_pos (v : SignDeformationRay) := (F_pos v).mapBicone bicone
  let e_pos (v : SignDeformationRay) : S_pos v ≅ (b_pos v).pt := eStage v ≪≫ (F_pos v).mapIso eU
  let Upos (v : SignDeformationRay) (k : Fin l) := (F_pos v).obj (U k)
  let Flag := {a : Fin r → ℝ // Function.Injective (w a)}
  let XFlag (v : SignDeformationRay) (a : Flag) := zeroSignFlagPrincipal a.val a.property Z₀ (rayParameter v)
  let first : Flag := ⟨x, hx⟩
  let last : Flag := ⟨-x, hxopp⟩
  choose eInitial heInitial using hInitialFlag
  choose eOpposite heOpposite using hOppositeFlag
  let eStart (v : SignDeformationRay) : S_pos v ≅ XFlag v first := eInitial v
  let eEnd (v : SignDeformationRay) : S_neg v ≅ XFlag v last :=
    zeroSignOppositeParabolicRay_iso S ν h v.val ≪≫ eOpposite v
  have hFlagOperators :=
    zeroSignFlag_normalized_knappStein_family (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) S.val rayParameter hRayReal
  refine hFlagOperators.elim fun KS hKS ↦ ?_
  have hRegularComp := hKS.1
  have hRegCone := hKS.2.1
  have hKSCompact := hKS.2.2.1
  have hKSWall := hKS.2.2.2.1
  have hKSPositive := hKS.2.2.2.2
  have hStartDominant (v : SignDeformationRay) (p q : Fin r ⊕ Fin r)
      (hpq : w x p < w x q) : w (xRay v) p ≤ w (xRay v) q := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_gt hpq) (hRefine q p ((horder v q p).mp h))
  have hLong (v : SignDeformationRay) : KS.regular v first last :=
    hRegCone v first last (fun p q hpq _ ↦ hStartDominant v p q hpq)
  let A (v : SignDeformationRay) : S_pos v ⟶ S_neg v :=
    (eStart v).hom ≫ KS.operator v first last (hLong v) ≫ (eEnd v).inv
  let longOperator (v : SignDeformationRay) : (b_pos v).pt ⟶ S_neg v :=
    (e_pos v).inv ≫ A v
  have hPositive (v : SignDeformationRay) (i : Fin l) :
      SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData r) ((b_pos v).ι i ≫ longOperator v) := by
    let iU := bicone.ι i ≫ eU.inv
    let e := (eStart v).symm ≪≫ eStage v
    let eFine := (zeroSignFlagNormalizedData x).parameterEvaluation (P₀).preservesBracket
      (zeroSignFlagParameter x hx (rayParameter v)) Z₀
    have he : (eIn.comp (evOut v)).comp (Representations.linearMap e.hom) = eFine := by
      apply LinearMap.ext
      intro z
      let u := Representations.linearMap (eStart v).inv z
      have hi : Representations.linearMap (eStart v).hom u = z :=
        LinearMap.congr_fun (congrArg Representations.linearMap (eStart v).inv_hom_id) z
      exact (LinearMap.congr_fun (heStage v) u).trans
        ((LinearMap.congr_fun (heInitial v) u).symm.trans (congrArg eFine hi))
    have h := hKSPositive v last (hLong v) c hRefine hFineOpposite
      (fun p q ↦ (horder v p q).symm) f hf (φ v) (hφ v) (hφcoord v)
      e he bicone hU eU i
    have hj := Representations.injective_of_mono (eEnd v).inv
    have hStageMap {D₁ D₂ : Type 1} [Category.{0} D₁] [Category.{0} D₂]
        (R : D₁ ⥤ D₂) {W₀ W₁ W₂ : D₁} (f : W₀ ⟶ W₂) (t : W₁ ≅ W₂)
        {A₁ A₂ A₃ A₄ : D₂} (s : A₁ ≅ R.obj W₁) (p : A₁ ≅ A₂)
        (g : A₂ ⟶ A₃) (q : A₃ ⟶ A₄) :
        R.map f ≫ (s ≪≫ R.mapIso t).inv ≫ p.hom ≫ g ≫ q =
          (R.map (f ≫ t.inv) ≫ (p.symm ≪≫ s).inv ≫ g) ≫ q := by
      simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
    have hmap : (b_pos v).ι i ≫ longOperator v =
        ((F_pos v).map iU ≫ e.inv ≫ KS.operator v first last (hLong v)) ≫ (eEnd v).inv :=
      hStageMap (F_pos v) (bicone.ι i) eU (eStage v) (eStart v)
        (KS.operator v first last (hLong v)) (eEnd v).inv
    exact Eq.mpr (congrArg (fun a : (F_pos v).obj (U i) ⟶ S_neg v ↦
      SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData r) a) hmap)
      (h.comp_injective (eEnd v).inv hj)
  have hFibre (v : SignDeformationRay) (i : Fin l) :=
    splitFlag_compactEquiv c (U i) (χL v₀) (χL v) rfl rfl
  have hCompact (v : SignDeformationRay) (i : Fin l) :
      letI := (Upos v₀ i).coaction
      letI := (Upos v i).coaction
      ∃ u : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (Upos v₀ i).V (Upos v i).V, Function.Bijective u :=
    Exists.imp (fun _ h ↦ h.1) (hFibre v i)
  have hFlagFibre (v : SignDeformationRay) (a : Flag) :=
    zeroSignFlagPrincipal_compactEquiv a.val a.property Z₀ (rayParameter v) (rayParameter v₀)
  choose jFlag hjFlag heFlag using hFlagFibre
  let fibreHom (A B : Representations.{0} (P₀).pairCoordinates) :=
    letI := A.coaction
    letI := B.coaction
    TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) A.V B.V
  let fibreComp (A B C : Representations.{0} (P₀).pairCoordinates)
      (g : fibreHom B C) (f : fibreHom A B) : fibreHom A C :=
    letI := A.coaction
    letI := B.coaction
    letI := C.coaction
    TauCeti.Comodule.Hom.comp g f
  let evFlag (v : SignDeformationRay) (a : Flag) :=
    (zeroSignFlagNormalizedData a.val).parameterEvaluation (P₀).preservesBracket
      (zeroSignFlagParameter a.val a.property (rayParameter v)) Z₀
  have hSelection :
      ∃ (D₀ : MovingSignSelectedLong S_pos S_neg δ)
        (dFibre : ∀ v, fibreHom (D₀.source v₀) (D₀.source v))
        (eDest : ∀ v, D₀.target v ≅ XFlag v last),
        (∀ v, Function.Bijective (dFibre v)) ∧
        (∀ v, D₀.long v ≫ (eDest v).hom =
          (D₀.inclusion v ≫ (eStart v).hom) ≫ KS.operator v first last (hLong v)) ∧
        (∀ v u, jFlag v first (Representations.linearMap (D₀.inclusion v ≫ (eStart v).hom) (dFibre v u)) =
            Representations.linearMap (D₀.inclusion v₀ ≫ (eStart v₀).hom) u) := by
    have hLongImage := movingSign_select_positive_long q₀ hY δ hδLowest
      Upos b_pos e_pos hsurj A hCompact hPositive
    obtain ⟨i, hAImage⟩ := hLongImage
    let iU := bicone.ι i ≫ eU.inv
    let evSel (v : SignDeformationRay) := OL.parameterEvaluation (P₀).preservesBracket (χL v) (U i)
    choose dFibre hFibreBijective hFibreEvaluation using fun v ↦ hFibre v i
    letI (v : SignDeformationRay) : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        ((F_pos v).obj (U i)).V := ((F_pos v).obj (U i)).coaction
    let D₀ := MovingSignSelectedLong.of_temperedSummand Upos b_pos e_pos longOperator i δ hAImage
    have hFineLong (v : SignDeformationRay) : D₀.long v ≫ (eEnd v).hom =
        (D₀.inclusion v ≫ (eStart v).hom) ≫ KS.operator v first last (hLong v) := by
      change ((b_pos v).ι i ≫ (e_pos v).inv ≫ (eStart v).hom ≫
        KS.operator v first last (hLong v) ≫ (eEnd v).inv) ≫ (eEnd v).hom =
        (((b_pos v).ι i ≫ (e_pos v).inv) ≫ (eStart v).hom) ≫ KS.operator v first last (hLong v)
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    let inc (v : SignDeformationRay) := D₀.inclusion v ≫ (eStart v).hom
    have hEvalInc (v : SignDeformationRay) (u : (D₀.source v).V) :
        evFlag v first (Representations.linearMap (inc v) u) = eIn (Representations.linearMap iU (evSel v u)) := by
      have hmap : D₀.inclusion v ≫ (eStage v).hom = (F_pos v).map iU :=
        lineStage_inclusion_comp (F_pos v) (bicone.ι i) eU (eStage v)
      let z := Representations.linearMap (D₀.inclusion v) u
      have hz := LinearMap.congr_fun (congrArg Representations.linearMap hmap) u
      have hev := LinearMap.congr_fun
        (OL.parameterEvaluation_map (P₀).preservesBracket (χL v) (U i) iU) u
      exact (LinearMap.congr_fun (heInitial v) z).trans
        ((LinearMap.congr_fun (heStage v) z).symm.trans
          (congrArg eIn ((congrArg (evOut v) hz).trans hev)))
    have hIncNaturality (v : SignDeformationRay) (u : (D₀.source v₀).V) :
        jFlag v first (Representations.linearMap (inc v) (dFibre v u)) = Representations.linearMap (inc v₀) u := by
      let a := Representations.toComoduleHom (Representations.morphism_intertwines (inc v))
      let a₀ := Representations.toComoduleHom (Representations.morphism_intertwines (inc v₀))
      let g := fibreComp (D₀.source v₀) (XFlag v first) (XFlag v₀ first) (jFlag v first)
        (fibreComp (D₀.source v₀) (D₀.source v) (XFlag v first) a (dFibre v))
      have hEq := (zeroSignFlagNormalizedData x).innerEvaluation_cancel_compact
        (P₀).preservesBracket (zeroSignFlagParameter x hx (rayParameter v₀)) Z₀
        (lemma47_original_parabolic_compact_tangent_span r x) (D₀.source v₀).coaction g a₀
        (fun y ↦ (heFlag v first (Representations.linearMap (inc v) (dFibre v y))).trans
          ((hEvalInc v (dFibre v y)).trans
            ((congrArg (fun z : (U i).V ↦ eIn (Representations.linearMap iU z))
              (hFibreEvaluation v y)).trans (hEvalInc v₀ y).symm)))
      exact DFunLike.congr_fun hEq u
    exact ⟨D₀, dFibre, eEnd, hFibreBijective, hFineLong, hIncNaturality⟩
  refine Exists.elim hSelection fun D₀ hD ↦ Exists.elim hD fun dFibre hE ↦ Exists.elim hE fun eDest hChosen ↦ ?_
  have hFibreBijective := hChosen.1
  have hFineLong := hChosen.2.1
  have hIncNaturality := hChosen.2.2
  let eFibre (v : SignDeformationRay) : (D₀.source v₀).V ≃ₗ[ℂ] (D₀.source v).V :=
    LinearEquiv.ofBijective
      (@TauCeti.Comodule.Hom.toLinearMap ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (D₀.source v₀).V (D₀.source v).V _ _ _ _ _ _ (D₀.source v₀).coaction _ _ (D₀.source v).coaction
        (dFibre v)) (hFibreBijective v)
  let sq (κ : CompactType (compactSymplecticCoordinateAlgebra r)) (v : SignDeformationRay) :
      signMultiplicity κ (D₀.source v) ≃ₗ[ℂ] signMultiplicity κ (D₀.source v₀) :=
    (signMultiplicityEquiv κ (X := D₀.source v₀) (Z := D₀.source v) (eFibre v)
      (@TauCeti.Comodule.Hom.map_coact ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
        (D₀.source v₀).V (D₀.source v).V _ _ _ _ _ _ (D₀.source v₀).coaction _ _ (D₀.source v).coaction
        (dFibre v))).symm
  let inc (v : SignDeformationRay) := D₀.inclusion v ≫ (eStart v).hom
  have hInc (κ : CompactType (compactSymplecticCoordinateAlgebra r)) (v : SignDeformationRay)
      (t : signMultiplicity κ (D₀.source v)) (u : Fin κ.dim → ℂ) :
      jFlag v first (Representations.linearMap (inc v) (t u)) =
        Representations.linearMap (inc v₀) (sq κ v t u) := by
    have hu : dFibre v (sq κ v t u) = t u := (eFibre v).apply_symm_apply (t u)
    exact (congrArg (fun z ↦ jFlag v first (Representations.linearMap (inc v) z)) hu.symm).trans
      (hIncNaturality v (sq κ v t u))
  have hGallery := moving_sign_lines_compact_gallery S ν hν hreal ℓ h hℓ hgap hfixed
    D₀ hxopp KS hRegularComp hRegCone hKSCompact hKSWall hStartDominant hLong inc eDest hFineLong
    sq jFlag hjFlag heFlag hInc
  obtain ⟨gallery⟩ := hGallery
  exact zeroSign_conclusion_of_gallery hlen S ν h hreal q₀ hq₀ δ τ hδ hτ hmoving hY hδY hm₀
    D₀ gallery eStart heInitial (fun v ↦ jFlag v first) (fun v ↦ hjFlag v first)
      (fun v ↦ heFlag v first) dFibre hFibreBijective hIncNaturality

end Lines

end ClassicalFPP.SectionFour
