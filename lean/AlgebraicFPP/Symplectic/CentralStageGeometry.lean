import AlgebraicFPP.Symplectic.ProductGradingSpaces
import ClassicalFPP.SectionFourCentralCutPositive
import ClassicalFPP.SectionFourOriginalGradedCompact
import ClassicalFPP.SectionFourContentTransformStages
import ClassicalFPP.SectionFourContentStagesRadical
import ClassicalFPP.SectionFourNestedRelativeDegree
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.SectionFourCompactPointSeparation
import ClassicalFPP.SectionFourCompactProductDefiningMatrices
import ClassicalFPP.SectionFourCentralZeroCompactRestriction
import ClassicalFPP.SectionFourContentLeviProductModule
import ClassicalFPP.SectionFourCharacterTwistForms
import ClassicalFPP.ProductCoordinateBialgebra
import ClassicalFPP.ZuckermanProduct
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionFourOriginalLeviCenterFixed
import ClassicalFPP.LieSubpairCovariance

/-! The relative parabolic and radical at the central stage. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Matrix WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

local notation "d" => signedContent μ
local notation "c" => centralContentValue ∘ d
local notation "m" => centralContentIntermediateValue ∘ d
local notation "r" => (contentLevelIndexSet c 0).card
local notation "ν" => centralContentFactorWeight μ
local notation "e" => zeroFirstProductAxes c
local notation "k" => (nonzeroContentIndexSet c).card
local notation "S" => originalGradedLevi k (c ∘ (e).symm ∘ Sum.inr)
local notation "L" => originalGradedLevi n c
local notation "G" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "E" => zeroFactorProductLieEquiv c
local notation "ιCartan" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)

private theorem coarseExteriorCartan (H : originalNativeFullCartan n) :
    ((E).symm ((ιCartan) H)).2 =
      (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi k
        (c ∘ (e).symm ∘ Sum.inr)))
        (originalFullCartanRestrictionLie (fun i : Fin k ↦ (e).symm (.inr i)) H) := by
  exact congrArg Prod.snd (contentLeviProductLieEquiv_cartan c (e)
    (zeroFirstProductAxes_abs_disjoint c) H)

include hμ in
/-- On the coarse Levi, the intermediate grading acts on the central
symplectic factor by its intrinsic fine grading. Its action on the
exterior factor is zero. -/
theorem centralContentIntermediate_adjoint (x : G₀ × S) :
    (E).symm ⁅(ιCartan) (originalNativeFullCartanParameter n m), (E) x⁆ =
      (⁅(originalNativeFullCartanParameter r (signedContent ν)).val, x.1⁆, 0) := by
  let H := originalNativeFullCartanParameter n m
  let Hc := originalNativeFullCartanParameter n c
  let H₀ := originalNativeFullCartanParameter r (signedContent ν)
  have hfirst : ((E).symm ((ιCartan) H)).1 = H₀.val := by
    have h := DFunLike.congr_fun (zeroFactorCartanRestriction_square c) H
    change (zeroFactorCartanRestriction c H).val = _ at h
    have hH : zeroFactorCartanRestriction c H = H₀ := by
      change originalFullCartanRestriction (contentLevelIndex c 0)
        (originalNativeFullCartanParameter n m) = H₀
      rw [originalFullCartanRestriction_parameter]
      congr 1
      funext i
      change m (contentLevelIndex c 0 i) = signedContent ν i
      rw [← zeroFirstProductAxes_zero c i]
      exact congrFun (centralContentIntermediate_central μ hμ) i
    exact h.symm.trans (congrArg Subtype.val hH)
  have hsecond : ((E).symm ((ιCartan) H)).2 = ((E).symm ((ιCartan) Hc)).2 := by
    rw [coarseExteriorCartan μ H, coarseExteriorCartan μ Hc]
    change LieSubalgebra.inclusion _ (originalFullCartanRestriction _ H) =
      LieSubalgebra.inclusion _ (originalFullCartanRestriction _ Hc)
    rw [originalFullCartanRestriction_parameter, originalFullCartanRestriction_parameter]
    exact congrArg
      (fun a : Fin k → ℝ ↦ LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi k
        (c ∘ (e).symm ∘ Sum.inr)) (originalNativeFullCartanParameter k a))
      (centralContentIntermediate_exterior μ)
  have hz : ⁅(ιCartan) Hc, (E) x⁆ = 0 := by
    apply Subtype.ext
    exact (originalNativeParameterElement_centralizer n c ((E) x).val).mpr ((E) x).property
  have he := congrArg (fun y : L ↦ ((E).symm y).2) hz
  change ((E).symm ⁅(ιCartan) Hc, (E) x⁆).2 = ((E).symm 0).2 at he
  rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, map_zero] at he
  rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply]
  refine Prod.ext (congrArg (fun z : G₀ ↦ ⁅z, x.1⁆) hfirst) ?_
  change ⁅((E).symm ((ιCartan) H)).2, x.2⁆ = 0
  rw [hsecond]
  exact he

local notation "Hs" => originalNativeFullCartanParameter n m
local notation "H₀" => originalNativeFullCartanParameter r (signedContent ν)
local notation "T" => (LieAlgebra.ad ℂ L ((ιCartan) (Hs)))
local notation "T₀" => originalCompactGradingAction r (signedContent ν)
local notation "Tm" => originalCompactGradingAction n m

private theorem centralContentIntermediate_outer_grading (s : Set ℂ) (x : L) :
    x.val ∈ originalGradingPart n m s ↔ x ∈ ⨆ z : ℂ, ⨆ (_ : z ∈ s), (T).eigenspace z := by
  constructor
  · intro hx
    have h := map_gradingSum_mem Tm T (originalGradedLeviLinear n c)
      (originalGradedLeviLinear_cartan n c (Hs)) s hx
    rwa [originalGradedLeviLinear_left] at h
  · intro hx
    exact map_gradingSum_mem T Tm (originalGradedLevi n c).incl.toLinearMap
      (fun _ ↦ rfl) s hx

include hμ in
private theorem centralContentIntermediate_relativeGrading (s : Set ℂ) (x : G₀ × S) :
    ((E) x).val ∈ originalGradingPart n m s ↔
      x.1 ∈ originalGradingPart r (signedContent ν) s ∧ (0 ∉ s → x.2 = 0) := by
  rw [centralContentIntermediate_outer_grading μ]
  exact mem_gradingSum_prod_zero_iff (E).toLinearEquiv T₀ T
    (centralContentIntermediate_adjoint μ hμ) s x

include hμ in
/-- The relative parabolic for the final stage is the intrinsic central
fine parabolic times the entire exterior Levi. -/
theorem centralContentIntermediate_relativeParabolic (x : G₀ × S) :
    ((E) x).val ∈ originalGradedParabolic n m ↔
      x.1 ∈ originalGradedParabolic r (signedContent ν) := by
  change ((E) x).val ∈ (originalGradedParabolic n m).toSubmodule ↔
    x.1 ∈ (originalGradedParabolic r (signedContent ν)).toSubmodule
  rw [originalGradedParabolic_eq_gradingPart, originalGradedParabolic_eq_gradingPart,
    centralContentIntermediate_relativeGrading μ hμ]
  simp

include hμ in
/-- The relative nilradical is the intrinsic central nilradical with
zero exterior component. This is the nilradical in the determinant
normalization of the final induction stage. -/
theorem centralContentIntermediate_relativeRadical (x : G₀ × S) :
    ((E) x).val ∈ originalGradedRadical n m ↔
      x.1 ∈ originalGradedRadical r (signedContent ν) ∧ x.2 = 0 := by
  change ((E) x).val ∈ (originalGradedRadical n m).toSubmodule ↔
    x.1 ∈ (originalGradedRadical r (signedContent ν)).toSubmodule ∧ x.2 = 0
  rw [originalGradedRadical_eq_gradingPart, originalGradedRadical_eq_gradingPart,
    centralContentIntermediate_relativeGrading μ hμ]
  simp

local notation "P₀" => originalGradedParabolic r (signedContent ν)
local notation "N₀" => originalGradedRadical r (signedContent ν)
local notation "P" => (originalGradedParabolic n m).comap (L).incl
local notation "relativeRadical" => (originalGradedRadical n m).comap (L).incl

/-- The product Lie equivalence restricts to the actual relative
parabolic of the central stage. -/
def centralContentIntermediate_relativeParabolicEquiv : (P₀ × S) ≃ₗ⁅ℂ⁆ P where
  toFun x := ⟨(E) (x.1.val, x.2),
    (centralContentIntermediate_relativeParabolic μ hμ (x.1.val, x.2)).mpr x.1.property⟩
  invFun z := (⟨((E).symm z.val).1,
    (centralContentIntermediate_relativeParabolic μ hμ ((E).symm z.val)).mp
      (by rw [LieEquiv.apply_symm_apply]; exact z.property)⟩, ((E).symm z.val).2)
  left_inv x := by
    have he := (E).symm_apply_apply (x.1.val, x.2)
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext h₁) h₂
  right_inv z := Subtype.ext ((E).apply_symm_apply z.val)
  map_add' x y := Subtype.ext ((E).map_add (x.1.val, x.2) (y.1.val, y.2))
  map_smul' a x := Subtype.ext ((E).map_smul a (x.1.val, x.2))
  map_lie' {x y} := Subtype.ext ((E).map_lie (x.1.val, x.2) (y.1.val, y.2))

/-- The intrinsic central nilradical maps onto the entire relative
nilradical. The inclusion is the original inclusion in the first
factor of the coarse Levi. -/
def centralContentIntermediate_relativeRadicalEquiv : N₀ ≃ₗ[ℂ] relativeRadical where
  toFun x := ⟨(E) (x.val, 0),
    (centralContentIntermediate_relativeRadical μ hμ (x.val, 0)).mpr ⟨x.property, rfl⟩⟩
  invFun z := ⟨((E).symm z.val).1,
    ((centralContentIntermediate_relativeRadical μ hμ ((E).symm z.val)).mp
      (by rw [LieEquiv.apply_symm_apply]; exact z.property)).1⟩
  left_inv x := Subtype.ext (congrArg Prod.fst ((E).symm_apply_apply (x.val, 0)))
  right_inv z := by
    have h := (centralContentIntermediate_relativeRadical μ hμ ((E).symm z.val)).mp
      (by rw [LieEquiv.apply_symm_apply]; exact z.property)
    apply Subtype.ext
    change (E) (((E).symm z.val).1, 0) = z.val
    rw [← h.2, Prod.eta, LieEquiv.apply_symm_apply]
  map_add' x y := by
    apply Subtype.ext
    change (E) (x.val + y.val, 0) = (E) (x.val, 0) + (E) (y.val, 0)
    rw [← map_add]
    exact congrArg (E) (by simp)
  map_smul' a x := by
    apply Subtype.ext
    change (E) (a • x.val, 0) = a • (E) (x.val, 0)
    rw [← map_smul]
    exact congrArg (E) (by simp)

include hμ in
/-- The fine-Levi projection of the relative parabolic acts on the
central entry by the intrinsic fine projection and retains the entire
exterior entry. -/
theorem centralContentIntermediate_relativeProjection (x : P₀) (y : S) :
    (originalGradedLeviLinear n m ((E) (x.val, y)).val).val =
      ((E) ((originalGradedLeviProjection r (signedContent ν) x).val, y)).val := by
  obtain ⟨v, z, hx⟩ := originalGradedParabolic_exists_split r (signedContent ν) x
  have hl : ((E) (v.val, y)).val ∈ originalGradedLevi n m := by
    apply (originalNativeParameterElement_centralizer n m _).mp
    change ⁅(Hs).val, ((E) (v.val, y)).val⁆ = 0
    have hv := (originalNativeParameterElement_centralizer r (signedContent ν) v.val).mpr v.property
    have h := centralContentIntermediate_adjoint μ hμ (v.val, y)
    change (E).symm ⁅(ιCartan) (Hs), (E) (v.val, y)⁆ = (⁅(H₀).val, v.val⁆, 0) at h
    rw [hv, show ((0 : G₀), (0 : S)) = 0 from rfl, ← (E).symm.map_zero] at h
    have h' := (E).symm.injective h
    exact congrArg Subtype.val h'
  have hn : ((E) (z.val, 0)).val ∈ originalGradedRadical n m :=
    (centralContentIntermediate_relativeRadical μ hμ (z.val, 0)).mpr ⟨z.property, rfl⟩
  have he : ((E) (x.val, y)).val = ((E) (v.val, y)).val + ((E) (z.val, 0)).val := by
    have h : (x.val, y) = (v.val, y) + (z.val, 0) := Prod.ext hx (add_zero y).symm
    exact congrArg Subtype.val ((congrArg (E) h).trans (map_add (E) _ _))
  rw [originalGradedLeviLinear_split n m _ ⟨_, hl⟩ ⟨_, hn⟩ he]
  have hπ : originalGradedLeviProjection r (signedContent ν) x = v :=
    originalGradedLeviLinear_split r (signedContent ν) _ v z hx
  rw [hπ]

theorem centralContentInclusion_compact_iff (x : G₀) :
    ((E) (x, 0)).val ∈ (originalSymplecticCartanPair n).k ↔
      x ∈ (originalSymplecticCartanPair r).k := by
  let C := compactLeviProductMatrixReindex (e) ℂ
  let A := (symplecticComplexification x).val
  let Y := ((E) (x, 0)).val
  let B := (symplecticComplexification Y).val
  have hB : B = C.symm (Matrix.fromBlocks A 0 0 0) := by
    change contentLeviMatrix
        (contentLeviProductLieJoin c (e) (zeroGradeLieEquiv (c ∘ (e).symm ∘ Sum.inl)
          (zeroFirstProductAxes_zero_grading c) x, 0)) = _
    rw [contentLeviProductLieJoin_matrix]
    simp only [contentLeviMatrix, zeroGradeLieEquiv_val, ZeroMemClass.coe_zero, map_zero, A, C]
  have hfix {a : ℕ} (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin a) ℝ) :
      X ∈ (originalSymplecticCartanPair a).k ↔
        -(symplecticComplexification X).val.transpose = (symplecticComplexification X).val := by
    rw [cartan_compact_iff_theta_fixed]
    have h := symplecticComplexification_theta (originalSymplecticCartanPair a).theta
      (fun _ ↦ rfl) X
    constructor
    · intro he
      exact h.symm.trans (congrArg (fun z ↦ (symplecticComplexification z).val) he)
    · intro he
      apply (symplecticComplexification (I := Fin a)).injective
      exact Subtype.ext (h.trans he)
  rw [hfix, hfix]
  change -B.transpose = B ↔ -A.transpose = A
  have ht : C B.transpose = (C B).transpose := rfl
  rw [← C.injective.eq_iff, map_neg, ht, hB, AlgEquiv.apply_symm_apply]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.fromBlocks_inj]

local notation "A₀" => compactLeviCoordinateAlgebra r (c ∘ (e).symm ∘ Sum.inl)
local notation "Aₑ" => compactLeviCoordinateAlgebra k (c ∘ (e).symm ∘ Sum.inr)
local notation "Bc" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "Bprod" => ℂ ⊗[ℝ] (A₀ ⊗[ℝ] Aₑ)
local notation "P₀K" => originalGradedLeviPair r (c ∘ (e).symm ∘ Sum.inl)
local notation "PₑK" => originalGradedLeviPair k (c ∘ (e).symm ∘ Sum.inr)
local notation "Z" => zeroGradeLieEquiv (c ∘ (e).symm ∘ Sum.inl)
  (zeroFirstProductAxes_zero_grading c)
local notation "coarseCoordinates" => compactLeviProductComplexHopfEquiv c (e)
  (fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij))

/-- The compact adjoint action on an element in the central factor
uses only the central entry of the original compact product point. -/
theorem centralContentIntermediate_coarseAdjoint (q : Bprod →ₐ[ℂ] ℂ) (x : G₀) :
    atPoint (q.comp (coarseCoordinates).toAlgEquiv.toAlgHom) (originalGradedLeviPair n c).adjoint
        ((E) (x, 0)) =
      (E) ((Z).symm (atPoint (q.comp (productCoordinateInl A₀ Aₑ).toAlgHom)
        (P₀K).adjoint ((Z) x)), 0) := by
  have h := originalGradedLevi_product_adjoint_atPoint c (e)
    (fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij))
    (toConv q) ((Z) x, 0)
  change contentLeviProductLieJoin c (e)
        (atPoint q (productPairCoordinates (P₀K) (PₑK)).adjoint ((Z) x, 0)) =
      atPoint (q.comp (coarseCoordinates).toAlgEquiv.toAlgHom) (originalGradedLeviPair n c).adjoint
        ((E) (x, 0)) at h
  rw [product_adjoint_atPoint (P₀K) (PₑK), map_zero] at h
  rw [← h]
  change contentLeviProductLieJoin c (e) _ =
    contentLeviProductLieJoin c (e) ((Z) ((Z).symm _), 0)
  rw [LieEquiv.apply_symm_apply]

section ActualStage

variable (hc : centralContentValue ∘ signedContent μ ≠ (0 : Fin n → ℝ))

/-- The intermediate and central-cut parabolics form an actual
normalized stage with the original rational compact restrictions. -/
def centralContentIntermediateNestedData :
    NestedNormalizedParabolicData
      (contentTransformParabolic n μ hμ centralContentIntermediateValue
        centralContentIntermediateValue_monotone centralContentIntermediateValue_odd
        (centralContentIntermediate_ne_zero μ hc))
      (centralContentParabolic n μ hμ hc) := by
  have he : centralContentValue ∘ m = c := funext fun a ↦ centralContentValue_intermediate (d a)
  have stage (a : Fin n → ℝ) (heq : centralContentValue ∘ m = a)
      (ha : a ≠ 0) (had : ∀ β : (originalNativeFullCartan n).root,
        (originalLowestPositiveCartan n μ hμ).rootBase.IsPos β →
          0 ≤ (β.1 (originalNativeFullCartanParameter n a)).re) :
      NestedNormalizedParabolicData
        (contentTransformParabolic n μ hμ centralContentIntermediateValue
          centralContentIntermediateValue_monotone centralContentIntermediateValue_odd
          (centralContentIntermediate_ne_zero μ hc))
        (originalAdaptedGradingParabolic n μ hμ a ha had) := by
    subst a
    exact adaptedGradingNestedData n μ hμ centralContentValue
      centralContentValue_monotone centralContentValue_odd m
      (centralContentIntermediate_ne_zero μ hc) ha
      (originalContentTransform_adapted n μ hμ centralContentIntermediateValue
        centralContentIntermediateValue_monotone centralContentIntermediateValue_odd) had
  exact stage c he hc (originalContentTransform_adapted n μ hμ centralContentValue
    centralContentValue_monotone centralContentValue_odd)

local notation "R" => (centralContentIntermediateNestedData μ hμ hc).relative
local notation "Bm" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n m
local notation "c₀" => c ∘ (e).symm ∘ Sum.inl
local notation "m₀" => m ∘ (e).symm ∘ Sum.inl
local notation "K₀" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r

theorem centralIntermediateCompact_separation (i : Fin r) (j : Fin k) :
    m ((e).symm (.inl i)) ≠ m ((e).symm (.inr j)) := by
  intro h
  exact centralIntermediateGrade_disjoint μ i j (congrArg abs h)

private def centralContentIntermediate_admissibleEquivalence :
    Subtype fun Ueq : (Representations.{0} (originalGradedLeviPair n m) ≌
      Representations.{0} (productPairCoordinates (originalGradedLeviPair r (signedContent ν)) (PₑK))) ↦
      ∀ Y : Representations.{0} (productPairCoordinates (originalGradedLeviPair r (signedContent ν)) (PₑK)),
        Y.IsHarishChandra → Y.IsIrreducible →
        (Ueq.inverse.obj Y).IsHarishChandra ∧ (Ueq.inverse.obj Y).IsIrreducible := by
  exact originalGradedLeviProductAdmissibleEquivalenceOn m (e) (centralIntermediateCompact_separation μ)
    (centralIntermediateGrade_disjoint μ) _ _ (centralContentIntermediate_central μ hμ)
      (centralContentIntermediate_exterior μ)

/-- The actual intermediate Levi has the central fine pair and the
unchanged exterior pair as its factors. -/
def centralContentIntermediate_productEquivalence :
    Representations.{0} (originalGradedLeviPair n m) ≌
      Representations.{0} (productPairCoordinates (originalGradedLeviPair r (signedContent ν)) (PₑK)) :=
  (centralContentIntermediate_admissibleEquivalence μ hμ).val

theorem centralContentIntermediate_productEquivalence_inverse_admissibility
    (Y : Representations.{0} (productPairCoordinates (originalGradedLeviPair r (signedContent ν)) (PₑK)))
    (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    let W : Representations.{0} (originalGradedLeviPair n m) :=
      (centralContentIntermediate_productEquivalence μ hμ).inverse.obj Y
    W.IsHarishChandra ∧ W.IsIrreducible :=
  (centralContentIntermediate_admissibleEquivalence μ hμ).property Y hY hI

/-- The actual coarse Levi has the central symplectic pair, written at
zero grading, and the very same exterior pair as factors. -/
def centralContentCoarse_productEquivalence :
    Representations.{0} (originalGradedLeviPair n c) ≌
      Representations.{0} (productPairCoordinates (P₀K) (PₑK)) :=
  originalGradedLeviProductEquivalence c (e)
    (fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij))
    (zeroFirstProductAxes_abs_disjoint c)

local notation "Cmid" => compactLeviProductComplexHopfEquiv m (e)
  (centralIntermediateCompact_separation μ)
local notation "Ic" => originalCompactProductLeftCoordinate n c (e) (coarseCoordinates)
local notation "Im" => originalCompactProductLeftCoordinate n m (e) (Cmid)
local notation "Zc" => zeroGradeCoordinateEquiv c₀ (zeroFirstProductAxes_zero_grading c)

/-- A block inclusion sends each restricted defining coordinate to the
corresponding defining coordinate of the full Levi. -/
private theorem compactBlock_entry {a : ℕ} (u : Fin n → ℝ) (v : Fin a → ℝ)
    (j : Fin a ⊕ Fin a → Fin n ⊕ Fin n)
    (ι : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra a v) →ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n u))
    (hι : (compactLeviComplexDefiningMatrix a v).map ι =
      (compactLeviComplexDefiningMatrix n u).submatrix j j)
    (x y : Fin a ⊕ Fin a) :
    ι (compactLeviComplexRestriction a v (compactComplexDefiningMatrix a x y)) =
      compactLeviComplexRestriction n u (compactComplexDefiningMatrix n (j x) (j y)) := by
  have hx := congrArg (fun M ↦ M x y) (compactLeviComplexDefiningMatrix_restriction a v)
  have hy := congrArg (fun M ↦ M (j x) (j y)) (compactLeviComplexDefiningMatrix_restriction n u)
  exact (congrArg ι hx.symm).trans ((congrArg (fun M ↦ M x y) hι).trans hy)

/-- Restriction to a fixed block commutes with any further Levi restriction
which preserves the ambient defining coordinates. -/
theorem centralContentBlock_restriction {a : ℕ} (u u' : Fin n → ℝ) (v v' : Fin a → ℝ)
    (j : Fin a ⊕ Fin a → Fin n ⊕ Fin n)
    (f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n u) →ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n u'))
    (hf : f.comp (compactLeviComplexRestriction n u) = compactLeviComplexRestriction n u')
    (ι : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra a v) →ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n u))
    (ι' : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra a v') →ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n u'))
    (hι : (compactLeviComplexDefiningMatrix a v).map ι =
      (compactLeviComplexDefiningMatrix n u).submatrix j j)
    (hι' : (compactLeviComplexDefiningMatrix a v').map ι' =
      (compactLeviComplexDefiningMatrix n u').submatrix j j) :
    ι'.comp (compactLeviComplexRestriction a v') =
      f.comp (ι.comp (compactLeviComplexRestriction a v)) := by
  have h : (ι'.comp (compactLeviComplexRestriction a v')).toAlgHom =
      (f.comp (ι.comp (compactLeviComplexRestriction a v))).toAlgHom := by
    apply compactComplexCoordinate_ext a
    apply Matrix.ext
    intro x y
    exact (compactBlock_entry u' v' j ι' hι' x y).trans
      ((DFunLike.congr_fun hf (compactComplexDefiningMatrix n (j x) (j y))).symm.trans
        (congrArg f (compactBlock_entry u v j ι hι x y).symm))
  exact DFunLike.ext _ _ (fun x ↦ DFunLike.congr_fun h x)

include hμ in
/-- Restricting the central compact factor through the intermediate
product or through the coarse product yields the same original
compact coordinate map. Both paths select the same defining block. -/
theorem centralContentIntermediate_compactRestriction_central :
    (Im).comp (compactLeviComplexRestriction r m₀) =
      (R).compact.coordinate.comp ((Ic).comp (compactLeviComplexRestriction r c₀)) := by
  exact centralContentBlock_restriction c m c₀ m₀
    (Sum.map (fun i ↦ (e).symm (.inl i)) (fun i ↦ (e).symm (.inl i)))
    (R).compact.coordinate (centralContentIntermediateNestedData μ hμ hc).compact_eq (Ic) (Im)
    (originalCompactProductLeftCoordinate_definingMatrix c (e) (coarseCoordinates)
      (compactLeviProductComplexHopfEquiv_matrix c (e)
        (fun i j h ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs h))))
    (originalCompactProductLeftCoordinate_definingMatrix m (e) (Cmid)
      (compactLeviProductComplexHopfEquiv_matrix m (e) (centralIntermediateCompact_separation μ)))

theorem centralContentIntermediate_centralCoordinate (x : ℂ ⊗[ℝ] A₀) :
    (Im) (compactLeviComplexRestriction r m₀ ((Zc) x)) =
      (R).compact.coordinate ((Ic) x) := by
  have hz : compactLeviComplexRestriction r c₀ ((Zc) x) = x :=
    (DFunLike.congr_fun (zeroGradeCoordinateEquiv_symm_restriction c₀
      (zeroFirstProductAxes_zero_grading c)).symm ((Zc) x)).trans ((Zc).symm_apply_apply x)
  exact (DFunLike.congr_fun (centralContentIntermediate_compactRestriction_central μ hμ hc)
    ((Zc) x)).trans (congrArg (fun y ↦ (R).compact.coordinate ((Ic) y)) hz)

end ActualStage
end ClassicalFPP.SectionFour
