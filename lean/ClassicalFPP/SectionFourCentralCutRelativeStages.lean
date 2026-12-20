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

private theorem map_gradingSum_mem
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : ∀ x, f (A x) = B (f x)) (s : Set ℂ) {x : V}
    (hx : x ∈ ⨆ z : ℂ, ⨆ (_ : z ∈ s), A.eigenspace z) :
    f x ∈ ⨆ z : ℂ, ⨆ (_ : z ∈ s), B.eigenspace z := by
  let U : Submodule ℂ W := ⨆ z : ℂ, ⨆ (_ : z ∈ s), B.eigenspace z
  have h : (⨆ z : ℂ, ⨆ (_ : z ∈ s), A.eigenspace z) ≤ U.comap f := by
    refine iSup_le fun z ↦ iSup_le fun hz y hy ↦ ?_
    change f y ∈ U
    apply Submodule.mem_iSup_of_mem z
    apply Submodule.mem_iSup_of_mem hz
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← hf, Module.End.mem_eigenspace_iff.mp hy, map_smul]
  exact h hx

local notation "Hs" => originalNativeFullCartanParameter n m
local notation "H₀" => originalNativeFullCartanParameter r (signedContent ν)
local notation "T" => (LieAlgebra.ad ℂ L ((ιCartan) (Hs)))
local notation "T₀" => originalCompactGradingAction r (signedContent ν)
local notation "Tm" => originalCompactGradingAction n m

private theorem mem_gradingSum_prod_zero_iff
    {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    (F : (V × W) ≃ₗ[ℂ] Z) (A : Module.End ℂ V) (D : Module.End ℂ Z)
    (hD : ∀ x : V × W, F.symm (D (F x)) = (A x.1, 0)) (s : Set ℂ) (x : V × W) :
    F x ∈ (⨆ z : ℂ, ⨆ (_ : z ∈ s), D.eigenspace z) ↔
      x.1 ∈ (⨆ z : ℂ, ⨆ (_ : z ∈ s), A.eigenspace z) ∧ (0 ∉ s → x.2 = 0) := by
  let p : Z →ₗ[ℂ] V := (LinearMap.fst ℂ V W).comp F.symm.toLinearMap
  let q : Z →ₗ[ℂ] W := (LinearMap.snd ℂ V W).comp F.symm.toLinearMap
  let i : V →ₗ[ℂ] Z := F.toLinearMap.comp (LinearMap.inl ℂ V W)
  have hp (z : Z) : p (D z) = A (p z) := by
    obtain ⟨z, rfl⟩ := F.surjective z
    change (F.symm (D (F z))).1 = A (F.symm (F z)).1
    rw [hD, F.symm_apply_apply]
  have hq (z : Z) : q (D z) = (0 : Module.End ℂ W) (q z) := by
    obtain ⟨z, rfl⟩ := F.surjective z
    change (F.symm (D (F z))).2 = 0
    rw [hD]
  have hi (z : V) : i (A z) = D (i z) := by
    apply F.symm.injective
    change F.symm (F (A z, 0)) = F.symm (D (F (z, 0)))
    rw [F.symm_apply_apply, hD]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have h := map_gradingSum_mem D A p hp s hx
      change (F.symm (F x)).1 ∈ (⨆ z : ℂ, ⨆ (_ : z ∈ s), A.eigenspace z) at h
      rwa [F.symm_apply_apply] at h
    · intro hzero
      have h := map_gradingSum_mem D (0 : Module.End ℂ W) q hq s hx
      have hbot : (⨆ z : ℂ, ⨆ (_ : z ∈ s), (0 : Module.End ℂ W).eigenspace z) ≤ ⊥ := by
        refine iSup_le fun z ↦ iSup_le fun hz y hy ↦ ?_
        have he := Module.End.mem_eigenspace_iff.mp hy
        change 0 = z • y at he
        exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp he.symm).resolve_left
          (fun hz' ↦ hzero (hz' ▸ hz)))
      have he := (Submodule.mem_bot ℂ).mp (hbot h)
      change (F.symm (F x)).2 = 0 at he
      rwa [F.symm_apply_apply] at he
  · rintro ⟨hx, hxzero⟩
    have h₁ := map_gradingSum_mem A D i hi s hx
    have h₂ : F (0, x.2) ∈ ⨆ z : ℂ, ⨆ (_ : z ∈ s), D.eigenspace z := by
      by_cases hzero : (0 : ℂ) ∈ s
      · apply Submodule.mem_iSup_of_mem (0 : ℂ)
        apply Submodule.mem_iSup_of_mem hzero
        apply Module.End.mem_eigenspace_iff.mpr
        rw [zero_smul]
        apply F.symm.injective
        rw [hD, A.map_zero, F.symm.map_zero] <;> rfl
      · have hz : ((0 : V), x.2) = (0 : V × W) := Prod.ext rfl (hxzero hzero)
        rw [hz, map_zero]
        exact Submodule.zero_mem _
    have he : F x = F (x.1, 0) + F (0, x.2) := by
      rw [← map_add]
      exact congrArg F (by ext <;> simp)
    rw [he]
    exact Submodule.add_mem _ h₁ h₂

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

private theorem centralContentInclusion_compact_iff (x : G₀) :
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
        (atPoint q (productAlgebraicPair (P₀K) (PₑK)).adjoint ((Z) x, 0)) =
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
    Subtype fun Ueq : (PairModule.{0} (originalGradedLeviPair n m) ≌
      PairModule.{0} (productAlgebraicPair (originalGradedLeviPair r (signedContent ν)) (PₑK))) ↦
      ∀ Y : PairModule.{0} (productAlgebraicPair (originalGradedLeviPair r (signedContent ν)) (PₑK)),
        Y.IsHarishChandra → Y.IsIrreducible →
        (Ueq.inverse.obj Y).IsHarishChandra ∧ (Ueq.inverse.obj Y).IsIrreducible := by
  exact originalGradedLeviProductAdmissibleEquivalenceOn m (e) (centralIntermediateCompact_separation μ)
    (centralIntermediateGrade_disjoint μ) _ _ (centralContentIntermediate_central μ hμ)
      (centralContentIntermediate_exterior μ)

/-- The actual intermediate Levi has the central fine pair and the
unchanged exterior pair as its factors. -/
def centralContentIntermediate_productEquivalence :
    PairModule.{0} (originalGradedLeviPair n m) ≌
      PairModule.{0} (productAlgebraicPair (originalGradedLeviPair r (signedContent ν)) (PₑK)) :=
  (centralContentIntermediate_admissibleEquivalence μ hμ).val

theorem centralContentIntermediate_productEquivalence_inverse_admissibility
    (Y : PairModule.{0} (productAlgebraicPair (originalGradedLeviPair r (signedContent ν)) (PₑK)))
    (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    let W : PairModule.{0} (originalGradedLeviPair n m) :=
      (centralContentIntermediate_productEquivalence μ hμ).inverse.obj Y
    W.IsHarishChandra ∧ W.IsIrreducible :=
  (centralContentIntermediate_admissibleEquivalence μ hμ).property Y hY hI

/-- The actual coarse Levi has the central symplectic pair, written at
zero grading, and the very same exterior pair as factors. -/
def centralContentCoarse_productEquivalence :
    PairModule.{0} (originalGradedLeviPair n c) ≌
      PairModule.{0} (productAlgebraicPair (P₀K) (PₑK)) :=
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
private theorem compactBlock_restriction {a : ℕ} (u u' : Fin n → ℝ) (v v' : Fin a → ℝ)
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
  exact compactBlock_restriction c m c₀ m₀
    (Sum.map (fun i ↦ (e).symm (.inl i)) (fun i ↦ (e).symm (.inl i)))
    (R).compact.coordinate (centralContentIntermediateNestedData μ hμ hc).compact_eq (Ic) (Im)
    (originalCompactProductLeftCoordinate_definingMatrix c (e) (coarseCoordinates)
      (compactLeviProductComplexHopfEquiv_matrix c (e)
        (fun i j h ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs h))))
    (originalCompactProductLeftCoordinate_definingMatrix m (e) (Cmid)
      (compactLeviProductComplexHopfEquiv_matrix m (e) (centralIntermediateCompact_separation μ)))

private theorem centralContentIntermediate_centralCoordinate (x : ℂ ⊗[ℝ] A₀) :
    (Im) (compactLeviComplexRestriction r m₀ ((Zc) x)) =
      (R).compact.coordinate ((Ic) x) := by
  have hz : compactLeviComplexRestriction r c₀ ((Zc) x) = x :=
    (DFunLike.congr_fun (zeroGradeCoordinateEquiv_symm_restriction c₀
      (zeroFirstProductAxes_zero_grading c)).symm ((Zc) x)).trans ((Zc).symm_apply_apply x)
  exact (DFunLike.congr_fun (centralContentIntermediate_compactRestriction_central μ hμ hc)
    ((Zc) x)).trans (congrArg (fun y ↦ (R).compact.coordinate ((Ic) y)) hz)

include hμ in
private theorem centralContentIntermediate_actualRadical_range :
    LinearMap.range (R).radicalEmbedding = (relativeRadical).toSubmodule := by
  have hr : LinearMap.range ((L).incl.toLinearMap.comp (R).radicalEmbedding) =
      (originalGradedRadical n m).toSubmodule ⊓ (L).toSubmodule :=
    (centralContentIntermediateNestedData μ hμ hc).radical_eq
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have he : ((R).radicalEmbedding v).val ∈
        LinearMap.range ((L).incl.toLinearMap.comp (R).radicalEmbedding) := ⟨v, rfl⟩
    rw [hr] at he
    exact he.1
  · intro hx
    have he : x.val ∈
        LinearMap.range ((L).incl.toLinearMap.comp (R).radicalEmbedding) := by
      rw [hr]
      exact ⟨hx, x.property⟩
    obtain ⟨v, hv⟩ := he
    exact ⟨v, Subtype.ext hv⟩

/-- The central nilradical identifies with the actual inducing
nilradical of the normalized relative stage, with its specified
embedding in the coarse Levi. -/
def centralContentIntermediate_actualRadicalEquiv : (R).radical.V ≃ₗ[ℂ] N₀ :=
  (LinearEquiv.ofBijective ((R).radicalEmbedding.codRestrict (relativeRadical).toSubmodule
    (fun v ↦ centralContentIntermediate_actualRadical_range μ hμ hc ▸ ⟨v, rfl⟩))
    ⟨fun _ _ h ↦ (R).radical_injective (congrArg Subtype.val h), fun x ↦ by
      have hx : x.val ∈ LinearMap.range (R).radicalEmbedding :=
        (centralContentIntermediate_actualRadical_range μ hμ hc).symm ▸ x.property
      obtain ⟨v, hv⟩ := hx
      exact ⟨v, Subtype.ext hv⟩⟩).trans
    (centralContentIntermediate_relativeRadicalEquiv μ hμ).symm

private theorem centralContentIntermediate_actualRadicalEquiv_embedding (v : (R).radical.V) :
    (R).radicalEmbedding v =
      (E) ((centralContentIntermediate_actualRadicalEquiv μ hμ hc v).val, 0) := by
  let f := centralContentIntermediate_relativeRadicalEquiv μ hμ
  have hz : (R).radicalEmbedding v ∈ (relativeRadical).toSubmodule := by
    rw [← centralContentIntermediate_actualRadical_range μ hμ hc]
    exact ⟨v, rfl⟩
  let z : relativeRadical := ⟨(R).radicalEmbedding v, hz⟩
  exact (congrArg Subtype.val (f.apply_symm_apply z)).symm

set_option maxHeartbeats 700000 in
/-- At every point of the actual relative compact group, the action
on the nilradical is obtained from the central adjoint action. The
point in the central compact group is the first entry of the image
of the original point in the coarse compact group. -/
theorem centralContentIntermediate_actualRadical_atPoint
    (p : Bm →ₐ[ℂ] ℂ) (v : (R).radical.V) :
    let q := (p.comp (R).compact.coordinate.toAlgHom).comp (coarseCoordinates).symm.toAlgEquiv.toAlgHom
    let q₀ := q.comp (productCoordinateInl A₀ Aₑ).toAlgHom
    let x := (centralContentIntermediate_actualRadicalEquiv μ hμ hc v).val
    (R).radicalEmbedding (atPoint p (R).radical.coaction v) =
      (E) ((Z).symm (atPoint q₀ (P₀K).adjoint ((Z) x)), 0) := by
  intro q q₀ x
  have he := atPoint_natural p (R).radicalEmbedding (R).radical_adjoint v
  rw [← he]
  have hc₀ : atPoint p (R).ambientPair.adjoint ((R).radicalEmbedding v) =
      atPoint (p.comp (R).compact.coordinate.toAlgHom)
        (originalGradedLeviPair n c).adjoint ((R).radicalEmbedding v) := by
    exact (congrArg (LinearMap.tensorComponent p.toLinearMap)
      (LinearMap.congr_fun (R).compact.adjoint_eq ((R).radicalEmbedding v))).trans
      (pairCoordinate_corestrict_atPoint (R).compact.coordinate
        (originalGradedLeviPair n c).adjoint p ((R).radicalEmbedding v))
  rw [hc₀, centralContentIntermediate_actualRadicalEquiv_embedding]
  have hq : q.comp (coarseCoordinates).toAlgEquiv.toAlgHom = p.comp (R).compact.coordinate.toAlgHom := by
    apply DFunLike.ext
    intro a
    change p ((R).compact.coordinate ((coarseCoordinates).symm ((coarseCoordinates) a))) =
      p ((R).compact.coordinate a)
    rw [BialgEquiv.symm_apply_apply]
  rw [← hq]
  exact centralContentIntermediate_coarseAdjoint μ q x

/-- The nilradical equivalence intertwines the full relative compact
action with the central action at the actual intermediate product
point. This includes every component of the compact group. -/
theorem centralContentIntermediate_actualRadical_central_atPoint
    (p : Bm →ₐ[ℂ] ℂ) (v : (R).radical.V) :
    let b := p.comp ((Im).comp (compactLeviComplexRestriction r m₀)).toAlgHom
    let U := centralContentIntermediate_actualRadicalEquiv μ hμ hc
    (U (atPoint p (R).radical.coaction v)).val =
      atPoint b (originalSymplecticCartanPair r).algebraicPair.adjoint (U v).val := by
  intro b U
  let q₀ := ((p.comp (R).compact.coordinate.toAlgHom).comp
    (coarseCoordinates).symm.toAlgEquiv.toAlgHom).comp (productCoordinateInl A₀ Aₑ).toAlgHom
  have hq : b.comp (Zc).toBialgHom.toAlgHom = q₀ :=
    AlgHom.ext fun a ↦ congrArg p (centralContentIntermediate_centralCoordinate μ hμ hc a)
  have he : (U (atPoint p (R).radical.coaction v)).val =
      (Z).symm (atPoint q₀ (P₀K).adjoint ((Z) (U v).val)) := by
    have h := (centralContentIntermediate_actualRadicalEquiv_embedding μ hμ hc
      (atPoint p (R).radical.coaction v)).symm.trans
      (centralContentIntermediate_actualRadical_atPoint μ hμ hc p v)
    exact congrArg Prod.fst ((E).injective h)
  have ha := zeroGradePair_adjoint c₀ (zeroFirstProductAxes_zero_grading c) b (U v).val
  have hp := congrArg (fun k' ↦ atPoint k' (P₀K).adjoint ((Z) (U v).val)) hq
  exact he.trans ((congrArg (Z).symm (ha.trans hp).symm).trans ((Z).symm_apply_apply _))

def castIntermediateCompactMap {u : ℕ} {a b : Fin u → ℝ} (h : a = b)
    (f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra u a) →ₐc[ℂ] Bm) :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra u b) →ₐc[ℂ] Bm := h ▸ f

private theorem castIntermediateCompactMap_restriction {u : ℕ} {a b : Fin u → ℝ} (h : a = b)
    (f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra u a) →ₐc[ℂ] Bm) :
    (castIntermediateCompactMap μ h f).comp (compactLeviComplexRestriction u b) =
      f.comp (compactLeviComplexRestriction u a) := by
  subst b
  rfl

/-- The compact inclusion of the intrinsic central fine Levi in the
intermediate Levi, on the prescribed original central axes. -/
def centralContentIntermediate_fineCompactMap :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent ν)) →ₐc[ℂ] Bm :=
  castIntermediateCompactMap μ (centralContentIntermediate_central μ hμ) (Im)

local notation "I₀" => centralContentIntermediate_fineCompactMap μ hμ

/-- The exterior coordinate map of the intermediate Levi uses the
same grading on the original exterior axes as the coarse Levi. -/
def centralContentIntermediate_exteriorCompactMap : (ℂ ⊗[ℝ] Aₑ) →ₐc[ℂ] Bm :=
  castIntermediateCompactMap μ (centralContentIntermediate_exterior μ)
    (originalCompactProductRightCoordinate n m (e) (Cmid))

local notation "Iₑ" => centralContentIntermediate_exteriorCompactMap μ
local notation "Lₑ" => originalCompactProductRightCoordinate n c (e) (coarseCoordinates)

/-- The exterior restriction is the identity in product coordinates. -/
theorem centralContentIntermediate_compactRestriction_exterior :
    (R).compact.coordinate.comp (Lₑ) = (Iₑ) := by
  apply DFunLike.ext
  intro a
  obtain ⟨x, rfl⟩ := compactLeviComplexRestriction_surjective k
    (c ∘ (e).symm ∘ Sum.inr) a
  let J := originalCompactProductRightCoordinate n m (e) (Cmid)
  have he := compactBlock_restriction c m
    (c ∘ (e).symm ∘ Sum.inr) (m ∘ (e).symm ∘ Sum.inr)
    (Sum.map (fun i ↦ (e).symm (.inr i)) (fun i ↦ (e).symm (.inr i)))
    (R).compact.coordinate (centralContentIntermediateNestedData μ hμ hc).compact_eq (Lₑ) J
    (originalCompactProductRightCoordinate_definingMatrix c (e) (coarseCoordinates)
      (compactLeviProductComplexHopfEquiv_matrix c (e)
        (fun i j h ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs h))))
    (originalCompactProductRightCoordinate_definingMatrix m (e) (Cmid)
      (compactLeviProductComplexHopfEquiv_matrix m (e) (centralIntermediateCompact_separation μ)))
  have hj := castIntermediateCompactMap_restriction μ (centralContentIntermediate_exterior μ) J
  exact DFunLike.congr_fun (hj.trans he).symm x

theorem productCoordinateLift_of_factors
    (A B : Type) [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    {D : Type} [CommRing D] [HopfAlgebra ℂ D]
    (F : (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) →ₐc[ℂ] D)
    (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] D) (g : (ℂ ⊗[ℝ] B) →ₐc[ℂ] D)
    (hf : ∀ x, F (productCoordinateInl A B x) = f x)
    (hg : ∀ y, F (productCoordinateInr A B y) = g y) :
    F = productCoordinateLift A B f g := by
  apply DFunLike.ext
  intro t
  obtain ⟨z, rfl⟩ := (productCoordinateTensorEquiv A B).surjective t
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [productCoordinateLift_tmul, productCoordinateTensorEquiv_tmul, map_mul, hf, hg]

/-- In product coordinates, the compact restriction of the relative
parabolic is restriction on the central factor and the identity on
the exterior factor, on the full rational coordinate algebras. -/
theorem centralContentIntermediate_compactRestriction_product :
    (R).compact.coordinate.comp (coarseCoordinates).symm.toBialgHom =
      productCoordinateLift A₀ Aₑ
        ((I₀).comp ((compactLeviComplexRestriction r (signedContent ν)).comp (Zc).toBialgHom))
        (Iₑ) := by
  apply productCoordinateLift_of_factors A₀ Aₑ
  · intro x
    have h := castIntermediateCompactMap_restriction μ
      (centralContentIntermediate_central μ hμ) (Im)
    exact (centralContentIntermediate_centralCoordinate μ hμ hc x).symm.trans
      (DFunLike.congr_fun h ((Zc) x)).symm
  · intro y
    exact DFunLike.congr_fun (centralContentIntermediate_compactRestriction_exterior μ hμ hc) y

local notation "U₀" => centralContentIntermediate_actualRadicalEquiv μ hμ hc
local notation "Krad" => originalGradedRadicalCoaction r (signedContent ν)

private theorem gradedRadical_inclusion_atPoint {u : ℕ} (a : Fin u → ℝ)
    (b : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra u a) →ₐ[ℂ] ℂ)
    (z : originalGradedRadical u a) :
    atPoint (b.comp (compactLeviComplexRestriction u a).toAlgHom)
      (originalSymplecticCartanPair u).algebraicPair.adjoint z.val =
      (atPoint b (originalGradedRadicalCoaction u a) z).val := by
  exact (pairCoordinate_corestrict_atPoint (compactLeviComplexRestriction u a)
    (originalSymplecticCartanPair u).algebraicPair.adjoint b z.val).symm.trans
    (atPoint_natural b (originalGradedRadical u a).incl.toLinearMap
      (originalGradedRadicalCoaction_adjoint u a) z)

/-- The entire compact coaction on the actual relative nilradical is
the intrinsic central compact coaction through the actual central
fine inclusion. -/
theorem centralContentIntermediate_actualRadical_fine_atPoint
    (p : Bm →ₐ[ℂ] ℂ) (v : (R).radical.V) :
    (U₀) (atPoint p (R).radical.coaction v) =
      atPoint (p.comp (I₀).toAlgHom) (Krad) ((U₀) v) := by
  have hb := castIntermediateCompactMap_restriction μ
    (centralContentIntermediate_central μ hμ) (Im)
  have hp := congrArg (fun f : K₀ →ₐc[ℂ] Bm ↦ atPoint (p.comp f.toAlgHom)
    (originalSymplecticCartanPair r).algebraicPair.adjoint ((U₀) v).val) hb.symm
  exact Subtype.ext ((centralContentIntermediate_actualRadical_central_atPoint μ hμ hc p v).trans
    (hp.trans (gradedRadical_inclusion_atPoint (signedContent ν) (p.comp (I₀).toAlgHom) ((U₀) v))))

private theorem cut_conj_of_intertwines {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (U : V ≃ₗ[ℂ] W)
    (F : V →ₗ[ℂ] V) (H : W →ₗ[ℂ] W) (h : ∀ x, U (F x) = H (U x)) :
    U.conj F = H := by
  exact LinearMap.ext fun x ↦ (h (U.symm x)).trans (congrArg H (U.apply_symm_apply x))

/-- The compact determinant coefficient of the actual relative
nilradical is the pullback of the intrinsic central coefficient.
This is an identity of rational characters on the full compact
group. -/
theorem centralContentIntermediate_relativeRadical_determinant :
    letI := (R).radical_finite
    letI := (R).radical.coaction
    let A := (TauCeti.Comodule.coefficientMatrix (C := Bm)
      (Module.finBasis ℂ (R).radical.V)).det
    let B₀ := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent ν)
    letI := (Krad)
    let B := (TauCeti.Comodule.coefficientMatrix (C := B₀)
      (Module.finBasis ℂ N₀)).det
    A = (I₀) B := by
  intro A B₀ B
  letI := (R).radical_finite
  apply compactLeviComplexAlgebraicPointsSeparate n m
  intro p
  let b := p.comp (I₀).toAlgHom
  let F := atPoint p (R).radical.coaction
  let H := atPoint b (Krad)
  have h := cut_conj_of_intertwines (U₀) F H
    (centralContentIntermediate_actualRadical_fine_atPoint μ hμ hc p)
  exact (det_atPoint p (R).radical.coaction).symm.trans
    ((LinearMap.det_conj F (U₀)).symm.trans
      ((congrArg LinearMap.det h).trans (det_atPoint b (Krad))))

private theorem centralContentIntermediate_parabolic_fst (X : (R).parabolic) :
    ((E).symm X.val).1 ∈ P₀ := by
  let Y : L := X.val
  have hY : Y.val ∈ originalGradedParabolic n m :=
    Eq.mp (congrArg (fun p : LieSubalgebra ℂ L ↦ Y ∈ p)
      (centralContentIntermediateNestedData μ hμ hc).parabolic_eq) X.property
  exact (centralContentIntermediate_relativeParabolic μ hμ ((E).symm Y)).mp
    (Eq.mpr (congrArg (fun z : L ↦ z.val ∈ originalGradedParabolic n m)
      ((E).apply_symm_apply Y)) hY)

private theorem centralContentIntermediate_bracket_fst (Y : L) (z : G₀) :
    ((E).symm ⁅Y, (E) (z, 0)⁆).1 = ⁅((E).symm Y).1, z⁆ := by
  rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply] <;> rfl

/-- The differential of the determinant character of the actual
relative nilradical is the central nilradical trace. The exterior
entry of a relative parabolic element contributes no trace. -/
theorem centralContentIntermediate_relativeRadical_trace (X : (R).parabolic) :
    let x := ((E).symm X.val).1
    have hx : x ∈ P₀ := centralContentIntermediate_parabolic_fst μ hμ hc X
    LinearMap.trace ℂ (R).radical.V ((R).radical.action X) =
      LinearMap.trace ℂ N₀
        ((LieAlgebra.ad ℂ G₀ x).restrict
          (fun _ hz ↦ originalGradedParabolic_lie_radical r (signedContent ν) hx hz)) := by
  intro x hx
  let U := centralContentIntermediate_actualRadicalEquiv μ hμ hc
  let A := (LieAlgebra.ad ℂ G₀ x).restrict
    (fun _ hz ↦ originalGradedParabolic_lie_radical r (signedContent ν) hx hz)
  have hi (v : (R).radical.V) : U ((R).radical.action X v) = A (U v) := by
    let Y : L := X.val
    have hv := centralContentIntermediate_actualRadicalEquiv_embedding μ hμ hc v
    have ha := centralContentIntermediate_actualRadicalEquiv_embedding μ hμ hc
      ((R).radical.action X v)
    have he : (E) ((U ((R).radical.action X v)).val, 0) = ⁅Y, (E) ((U v).val, 0)⁆ :=
      ha.symm.trans (((R).radical_action X v).trans (congrArg (fun z : L ↦ ⁅Y, z⁆) hv))
    have hfst := congrArg Prod.fst (((E).symm_apply_apply _).symm.trans (congrArg (E).symm he))
    exact Subtype.ext (hfst.trans (centralContentIntermediate_bracket_fst μ Y (U v).val))
  have hA := cut_conj_of_intertwines U ((R).radical.action X) A hi
  exact (LinearMap.trace_conj' ((R).radical.action X) U).symm.trans
    (congrArg (LinearMap.trace ℂ N₀) hA)

include hμ in
/-- The relative cohomological degree of the actual final stage is
the intrinsic degree of the central fine parabolic. -/
theorem centralContentIntermediate_relative_degree
    (h₀ : signedContent ν ≠ 0) :
    (R).degree = (originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀).degree := by
  let f := (L).incl.toLinearMap.comp
    ((E).toLinearEquiv.toLinearMap.comp (LinearMap.inl ℂ G₀ S))
  have hf : Function.Injective f := by
    intro a b h
    exact congrArg Prod.fst ((E).injective (Subtype.ext h))
  let centralCompactLie := (originalSymplecticCartanPair r).k.toSubmodule
  let K := (originalSymplecticCartanPair n).k.toSubmodule
  let V₀ := (N₀).toSubmodule ⊓ centralCompactLie
  let V := ((originalGradedRadical n m).toSubmodule ⊓ (L).toSubmodule) ⊓ K
  have he : V₀.map f = V := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨(centralContentIntermediate_relativeRadical μ hμ (x, 0)).mpr ⟨hx.1, rfl⟩,
        ((E) (x, 0)).property⟩, (centralContentInclusion_compact_iff μ x).mpr hx.2⟩
    · intro hz
      let w : L := ⟨z, hz.1.2⟩
      let p := (E).symm w
      have hw : w.val ∈ originalGradedRadical n m := hz.1.1
      have hp : p.1 ∈ N₀ ∧ p.2 = 0 :=
        (centralContentIntermediate_relativeRadical μ hμ p).mp
          (Eq.mpr (congrArg (fun t : L ↦ t.val ∈ originalGradedRadical n m)
            ((E).apply_symm_apply w)) hw)
      have hzw : f p.1 = z := by
        change ((E) (p.1, 0)).val = w.val
        rw [← hp.2, Prod.eta]
        exact congrArg Subtype.val ((E).apply_symm_apply w)
      refine ⟨p.1, ⟨hp.1, (centralContentInclusion_compact_iff μ p.1).mp ?_⟩, hzw⟩
      change f p.1 ∈ K
      rw [hzw]
      exact hz.2
  have hA := (centralContentIntermediateNestedData μ hμ hc).relative_degree_eq_embedded
    (compactCoordinateAlgebraicPointsSeparate n)
  change (R).degree = Module.finrank ℂ V at hA
  change (R).degree = Module.finrank ℂ V₀
  rw [hA, ← he]
  exact (Submodule.equivMapOfInjective f hf V₀).finrank_eq.symm

/-- The actual relative determinant character has exactly the
intrinsic central compact coefficient and the intrinsic central
infinitesimal character under the parabolic inclusion. -/
theorem centralContentIntermediate_determinant_normalization (h₀ : signedContent ν ≠ 0) :
    let Q₀ := originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀
    ((R).determinant.value : Bm) = (I₀) Q₀.determinantCharacter ∧
    ∀ X : (R).parabolic,
      let x := ((E).symm X.val).1
      have hx : x ∈ P₀ := centralContentIntermediate_parabolic_fst μ hμ hc X
      (R).determinant.differential X =
        Q₀.determinantTrace (Q₀.projection ⟨x, hx⟩) := by
  intro Q₀
  constructor
  · exact (pow_one (pairDeterminantCoefficient (R).radical)).trans
      (centralContentIntermediate_relativeRadical_determinant μ hμ hc)
  · intro X x hx
    have h := centralContentIntermediate_relativeRadical_trace μ hμ hc X
    change LinearMap.trace ℂ (R).radical.V ((R).radical.action X) =
      LinearMap.trace ℂ Q₀.u (Q₀.radicalAction ⟨x, hx⟩) at h
    have h₁ (t : ℂ) : ((1 : ℕ) : ℂ) * t = t := by rw [Nat.cast_one, one_mul]
    exact (h₁ (LinearMap.trace ℂ (R).radical.V ((R).radical.action X))).trans
      (h.trans (Q₀.trace_radicalAction_eq_trace_levi ⟨x, hx⟩))

/-- Normalized inflation in the relative stage multiplies the compact
action by the intrinsic central determinant. -/
theorem centralContentIntermediate_normalizedInflation_atPoint
    (h₀ : signedContent ν ≠ 0)
    (W : PairModule.{0} (originalGradedLeviPair n m)) (p : Bm →ₐ[ℂ] ℂ) (v : W.V) :
    let Q₀ := originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀
    atPoint p ((R).normalizedInflationFunctor.obj W).coaction v =
      (p.comp (I₀).toAlgHom) Q₀.determinantCharacter • atPoint p W.coaction v := by
  intro Q₀
  let F := PairModule.restrictLieFunctor (R).projection (R).projection_inclusion (R).projection_adjoint
  exact (pairCharacterTwist_atPoint (R).determinant (F.obj W) p v).trans
    (congrArg (fun a : Bm ↦ p a • atPoint p W.coaction v)
      (centralContentIntermediate_determinant_normalization μ hμ hc h₀).1)

/-- The middle degree of the intermediate parabolic splits into the
central-cut degree and the intrinsic central degree. -/
theorem centralContentIntermediate_degree_add (h₀ : signedContent ν ≠ 0) :
    (contentTransformParabolic n μ hμ centralContentIntermediateValue
      centralContentIntermediateValue_monotone centralContentIntermediateValue_odd
      (centralContentIntermediate_ne_zero μ hc)).degree =
      (centralContentParabolic n μ hμ hc).degree +
        (originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀).degree := by
  have he : centralContentValue ∘ m = c := funext fun a ↦ centralContentValue_intermediate (d a)
  have hle : originalGradedRadical n c ≤ originalGradedRadical n m := by
    simpa only [he] using originalGradedRadical_contentTransform_le n m centralContentValue
      centralContentValue_monotone centralContentValue_odd
  have hsplit : (originalGradedRadical n m).toSubmodule =
      (originalGradedRadical n c).toSubmodule ⊔
        ((originalGradedRadical n m).toSubmodule ⊓ (L).toSubmodule) := by
    simpa only [he] using originalGradedRadical_contentTransform_split n m centralContentValue
      centralContentValue_monotone centralContentValue_odd
  have h := (centralContentIntermediateNestedData μ hμ hc).degree_add
    (compactCoordinateAlgebraicPointsSeparate n) hle hsplit
  exact h.trans (congrArg (fun j ↦ (centralContentParabolic n μ hμ hc).degree + j)
    (centralContentIntermediate_relative_degree μ hμ hc h₀))

end ActualStage

end ClassicalFPP.SectionFour
