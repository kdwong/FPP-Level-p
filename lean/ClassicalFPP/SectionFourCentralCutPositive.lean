import ClassicalFPP.SectionFourCentralCutParameter
import ClassicalFPP.SectionFourOriginalPositiveCartanMap

/-! The positive system on the central factor, in the inherited order. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => contentLevelIndex c 0

/-- The central compact weight, indexed by the ordered zero axes of the
coarse grading. -/
def centralContentFactorWeight : Fin r → ℤ :=
  centralWeight μ ∘ Fin.cast (centralContentValue_zero_card μ)

local notation "ν" => centralContentFactorWeight μ

include hμ in
theorem centralContentFactorWeight_antitone : Antitone ν :=
  fun _ _ hij ↦ centralWeight_antitone μ hμ hij

include hμ in
private theorem centralContentFactorWeight_site (a : Fin r) : site ν a = site μ (ax a) := by
  let w := centralContentValue_zero_card μ
  calc
    _ = site (centralWeight μ) (Fin.cast w a) := by
      simp only [site, centralContentFactorWeight, Function.comp_apply, Fin.val_cast, w]
    _ = site μ (centralIndex μ (Fin.cast w a)) := central_site_eq μ _
    _ = _ := by
      rw [← centralContentValue_zero_axis μ hμ (Fin.cast w a), Fin.cast_cast, Fin.cast_eq_self]

/-- The same two sets of defining axes split both the fine and the
coarse Levi into central and exterior factors. -/
theorem centralContentFactor_fine_axes_disjoint (i : Fin k) (j : Fin r) :
    |signedContent μ ((zeroContentProductAxes c).symm (.inl i))| ≠
      |signedContent μ ((zeroContentProductAxes c).symm (.inr j))| := by
  intro he
  apply zeroContentProductAxes_abs_disjoint c i j
  change |centralContentValue (signedContent μ ((zeroContentProductAxes c).symm (.inl i)))| =
    |centralContentValue (signedContent μ ((zeroContentProductAxes c).symm (.inr j)))|
  rcases abs_eq_abs.mp he with h | h
  · rw [h]
  · rw [h, centralContentValue_odd, abs_neg]

private theorem signedContent_cast {p q : ℕ} (e : p = q) (w : Fin q → ℤ) (i : Fin p) :
    signedContent (w ∘ Fin.cast e) i = signedContent w (Fin.cast e i) := by
  subst q
  rfl

include hμ in
/-- The fine signed contents on the central factor are the original
fine contents on its defining axes. -/
theorem centralContentFactor_signedContent (a : Fin r) :
    signedContent ν a = signedContent μ (ax a) := by
  let w := centralContentValue_zero_card μ
  calc
    _ = signedContent (centralWeight μ) (Fin.cast w a) :=
      signedContent_cast w (centralWeight μ) a
    _ = signedContent μ (centralIndex μ (Fin.cast w a)) :=
      centralWeight_signedContent μ hμ (Fin.cast w a)
    _ = _ := by
      rw [← centralContentValue_zero_axis μ hμ (Fin.cast w a), Fin.cast_cast, Fin.cast_eq_self]

include hμ in
/-- A bound on the restored ambient coordinates of absolute content
one half restricts to those same fine axes of the central factor. -/
theorem centralContentFactor_half_coordinates_bound
    (ψ : Module.Dual ℂ (originalNativeFullCartan n)) {ℓ : ℝ}
    (hψ : ∀ i, |signedContent μ i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr ψ i).re| ≤ ℓ)
    (a : Fin r) (ha : |signedContent ν a| = 1 / 2) :
    |((originalNativeFullWeightBasis r).repr (zeroFactorFullParameter c ψ) a).re| ≤ ℓ := by
  rw [zeroFactorFullParameter_coordinates]
  apply hψ
  rwa [centralContentFactor_signedContent μ hμ] at ha

include hμ in
/-- The normalized Cartan element of the fine grading restricts to
the intrinsic fine grading element of the central factor. -/
theorem centralContentFactor_fineGrading_restriction :
    zeroFactorCartanRestriction c (originalNativeFullCartanParameter n (signedContent μ)) =
      originalNativeFullCartanParameter r (signedContent ν) := by
  change originalFullCartanRestriction (ax) (originalNativeFullCartanParameter n (signedContent μ)) =
    _
  rw [originalFullCartanRestriction_parameter]
  exact congrArg (originalNativeFullCartanParameter r)
    (funext (fun a ↦ (centralContentFactor_signedContent μ hμ a).symm))

private theorem positiveVector_sum_signs {m : ℕ} (wt : Fin m → ℤ) (a b : Fin m) :
    (0 < originalLowestPositiveVector wt a + originalLowestPositiveVector wt b ↔
      0 ≤ site wt a + site wt b) ∧
    (originalLowestPositiveVector wt a + originalLowestPositiveVector wt b < 0 ↔
      site wt a + site wt b < 0) := by
  have ha := originalLowestPerturbation_bounds m a
  have hb := originalLowestPerturbation_bounds m b
  have hp (h : 0 ≤ site wt a + site wt b) :
      0 < originalLowestPositiveVector wt a + originalLowestPositiveVector wt b := by
    have hz : 0 ≤ ((site wt a + site wt b : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hz
    unfold originalLowestPositiveVector
    linarith [ha.1, hb.1]
  have hn (h : site wt a + site wt b < 0) :
      originalLowestPositiveVector wt a + originalLowestPositiveVector wt b < 0 := by
    have hi : site wt a + site wt b ≤ -1 := by omega
    have hz : ((site wt a + site wt b : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hi
    push_cast at hz
    unfold originalLowestPositiveVector
    linarith [ha.2, hb.2]
  exact ⟨⟨fun h ↦ le_of_not_gt (fun hn₀ ↦ (not_lt_of_ge (hn hn₀).le) h), hp⟩,
    ⟨fun h ↦ lt_of_not_ge (fun hp₀ ↦ (not_lt_of_ge (hp hp₀).le) h), hn⟩⟩

include hμ in
/-- The intrinsic and inherited choices of positive roots on the
central factor give the same order on its signed defining axes. -/
theorem centralContentFactor_signed_order (a b : Fin r ⊕ Fin r) :
    signedRealDiagonal (originalLowestPositiveVector ν) a <
      signedRealDiagonal (originalLowestPositiveVector ν) b ↔
    signedRealDiagonal (originalLowestPositiveVector μ) (Sum.map ax ax a) <
      signedRealDiagonal (originalLowestPositiveVector μ) (Sum.map ax ax b) := by
  have hord (i j : Fin r) : originalLowestPositiveVector ν i < originalLowestPositiveVector ν j ↔
      originalLowestPositiveVector μ (ax i) < originalLowestPositiveVector μ (ax j) := by
    rw [(originalLowestPositiveVector_strictAnti ν (centralContentFactorWeight_antitone μ hμ)).lt_iff_gt,
      (originalLowestPositiveVector_strictAnti μ hμ).lt_iff_gt, (ax).lt_iff_lt]
  have hsum (i j : Fin r) :
      (0 < originalLowestPositiveVector ν i + originalLowestPositiveVector ν j ↔
        0 < originalLowestPositiveVector μ (ax i) + originalLowestPositiveVector μ (ax j)) ∧
      (originalLowestPositiveVector ν i + originalLowestPositiveVector ν j < 0 ↔
        originalLowestPositiveVector μ (ax i) + originalLowestPositiveVector μ (ax j) < 0) := by
    obtain ⟨hp, hn⟩ := positiveVector_sum_signs ν i j
    obtain ⟨hp', hn'⟩ := positiveVector_sum_signs μ (ax i) (ax j)
    rw [centralContentFactorWeight_site μ hμ i, centralContentFactorWeight_site μ hμ j] at hp hn
    exact ⟨hp.trans hp'.symm, hn.trans hn'.symm⟩
  rcases a with i | i <;> rcases b with j | j
  · exact hord i j
  · simpa only [signedRealDiagonal, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      lt_neg_iff_add_neg] using (hsum i j).2
  · simpa only [signedRealDiagonal, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      neg_lt_iff_pos_add] using (hsum j i).1
  · simpa only [signedRealDiagonal, Sum.map_inr, Sum.elim_inr, neg_lt_neg_iff] using hord j i

local notation "g₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "S" => originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
local notation "E" => zeroFactorProductLieEquiv c
local notation "f" => (originalGradedLevi n c).incl.comp ((E).toLieHom.comp (LieHom.inl ℂ g₀ S))

private theorem centralFactor_inclusion_injective : Function.Injective (f) := by
  intro u v h
  have he : (E) (u, 0) = (E) (v, 0) := Subtype.ext h
  exact congrArg Prod.fst ((E).injective he)

private theorem centralFactor_Cartan_inclusion (H : originalNativeFullCartan r) :
    (f) H.val = (zeroFactorCartanInclusion c H).val :=
  (congrArg (fun X : originalGradedLevi n c ↦ X.val)
    (DFunLike.congr_fun (zeroFactorCartanInclusion_square c) H)).symm

private theorem centralFactor_Cartan_bracket (H : originalNativeFullCartan n) (x : g₀) :
    ⁅H.val, (f) x⁆ = (f) ⁅(zeroFactorCartanRestriction c H).val, x⁆ := by
  let j := LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)
  have he : ⁅j H, (E) (x, 0)⁆ = (E) (⁅(zeroFactorCartanRestriction c H).val, x⁆, 0) := by
    apply (E).symm.injective
    change (E).symm ⁅j H, (E) (x, 0)⁆ =
      (E).symm ((E) (⁅(zeroFactorCartanRestriction c H).val, x⁆, 0))
    rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
    have hp : (zeroFactorCartanRestriction c H).val = ((E).symm (j H)).1 :=
      DFunLike.congr_fun (zeroFactorCartanRestriction_square c) H
    change (⁅((E).symm (j H)).1, x⁆, ⁅((E).symm (j H)).2, (0 : S)⁆) = _
    rw [← hp, lie_zero]
  exact congrArg (fun X : originalGradedLevi n c ↦ X.val) he

include hμ in
/-- The actual central inclusion identifies the intrinsic fine Levi
with the restriction of the ambient fine Levi. -/
theorem centralContentFactor_fineLevi_iff (x : g₀) :
    (f) x ∈ originalGradedLevi n (signedContent μ) ↔
      x ∈ originalGradedLevi r (signedContent ν) := by
  rw [← originalNativeParameterElement_centralizer n, ← originalNativeParameterElement_centralizer r]
  change ⁅(originalNativeFullCartanParameter n (signedContent μ)).val, (f) x⁆ = 0 ↔
    ⁅(originalNativeFullCartanParameter r (signedContent ν)).val, x⁆ = 0
  rw [centralFactor_Cartan_bracket μ, centralContentFactor_fineGrading_restriction μ hμ]
  constructor
  · intro hx
    exact centralFactor_inclusion_injective μ (hx.trans (map_zero (f)).symm)
  · intro hx
    rw [hx, map_zero]

include hμ in
/-- Within the coarse central factor the ambient fine nilradical
restricts to the intrinsic fine nilradical. -/
theorem centralContentFactor_fineRadical_iff (x : g₀) :
    (f) x ∈ originalGradedRadical n (signedContent μ) ↔
      x ∈ originalGradedRadical r (signedContent ν) := by
  exact originalPositiveCartanMap_mem_iff (signedContent ν) (signedContent μ) (f)
    (centralFactor_inclusion_injective μ) (zeroFactorCartanInclusion c)
    (zeroFactorCartanRestriction c) (centralFactor_Cartan_inclusion μ)
    (centralFactor_Cartan_bracket μ)
    (fun α ↦ by rw [centralContentFactor_fineGrading_restriction μ hμ]) x

include hμ in
/-- The fine parabolic of the central factor maps into the actual
relative parabolic, and the fine Levi projection commutes with
inclusion in the ambient algebra. -/
theorem centralContentFactor_fineProjection
    (x : originalGradedParabolic r (signedContent ν)) :
    (f) x.val ∈ originalGradedParabolic n (signedContent μ) ∧
      (originalGradedLeviLinear n (signedContent μ) ((f) x.val)).val =
        (f) (originalGradedLeviLinear r (signedContent ν) x.val).val := by
  obtain ⟨Y, Z, h⟩ := originalGradedParabolic_exists_split r (signedContent ν) x
  let Y' : originalGradedLevi n (signedContent μ) :=
    ⟨(f) Y.val, (centralContentFactor_fineLevi_iff μ hμ Y.val).mpr Y.property⟩
  let Z' : originalGradedRadical n (signedContent μ) :=
    ⟨(f) Z.val, (centralContentFactor_fineRadical_iff μ hμ Z.val).mpr Z.property⟩
  have hx : (f) x.val = Y'.val + Z'.val :=
    (congrArg (f) h).trans (map_add (f) Y.val Z.val)
  constructor
  · rw [hx]
    exact add_mem ((originalGradedLevi_le_parabolic n (signedContent μ)) Y'.property)
      ((originalGradedRadical_le_parabolic n (signedContent μ)) Z'.property)
  · rw [originalGradedLeviLinear_split n (signedContent μ) _ Y' Z' hx,
      originalGradedLeviLinear_split r (signedContent ν) _ Y Z h]

include hμ in
/-- Inclusion of the actual central Lie factor identifies its positive
root subalgebra with the intersection with the original positive root
subalgebra. -/
theorem centralContentFactor_positive_iff (x : g₀) :
    (f) x ∈ originalGradedRadical n (originalLowestPositiveVector μ) ↔
      x ∈ originalGradedRadical r (originalLowestPositiveVector ν) := by
  let R := zeroFactorCartanRestriction c
  have hsign (α : (originalNativeFullCartan r).root) :
      0 < (α.1 (originalNativeFullCartanParameter r (originalLowestPositiveVector ν))).re ↔
      0 < (α.1 (R (originalNativeFullCartanParameter n (originalLowestPositiveVector μ)))).re := by
    obtain ⟨a, b, _, he⟩ := originalNativeFull_root_coordinates r α
    have hR : R (originalNativeFullCartanParameter n (originalLowestPositiveVector μ)) =
        originalNativeFullCartanParameter r (originalLowestPositiveVector μ ∘ (ax)) :=
      originalFullCartanRestriction_parameter _ _
    rw [hR, he, he, originalNativeFullCartanCoordinates_parameter,
      originalNativeFullCartanCoordinates_parameter]
    have hr {m : ℕ} (v : Fin m → ℝ) (a : Fin m ⊕ Fin m) :
        (nativeSignedDiagonal (fun i ↦ (v i : ℂ)) a).re = signedRealDiagonal v a := by
      cases a <;> rfl
    have ha (a : Fin r ⊕ Fin r) :
        signedRealDiagonal (originalLowestPositiveVector μ ∘ (ax)) a =
          signedRealDiagonal (originalLowestPositiveVector μ) (Sum.map ax ax a) := by
      cases a <;> rfl
    simpa only [Complex.sub_re, hr, ha, sub_pos] using centralContentFactor_signed_order μ hμ b a
  exact originalPositiveCartanMap_mem_iff (originalLowestPositiveVector ν)
    (originalLowestPositiveVector μ) (f) (centralFactor_inclusion_injective μ)
    (zeroFactorCartanInclusion c) R (centralFactor_Cartan_inclusion μ)
    (centralFactor_Cartan_bracket μ) hsign x

private theorem productLeviEquiv_first_val_eq {rank leftRank rightRank : ℕ}
    (u v : Fin rank → ℝ) (axes : Fin rank ≃ Fin leftRank ⊕ Fin rightRank)
    (hu : ∀ i j, |u (axes.symm (.inl i))| ≠ |u (axes.symm (.inr j))|)
    (hv : ∀ i j, |v (axes.symm (.inl i))| ≠ |v (axes.symm (.inr j))|)
    (x : originalGradedLevi leftRank (u ∘ axes.symm ∘ Sum.inl))
    (y : originalGradedLevi leftRank (v ∘ axes.symm ∘ Sum.inl))
    (hxy : x.val = y.val) :
    (contentLeviProductLieEquiv u axes hu (x, 0)).val =
      (contentLeviProductLieEquiv v axes hv (y, 0)).val := by
  apply (symplecticComplexification (I := Fin rank)).injective
  apply Subtype.ext
  change contentLeviMatrix (contentLeviProductLieJoin u axes (x, 0)) =
    contentLeviMatrix (contentLeviProductLieJoin v axes (y, 0))
  rw [contentLeviProductLieJoin_matrix, contentLeviProductLieJoin_matrix]
  simp only [contentLeviMatrix, hxy, ZeroMemClass.coe_zero, map_zero]

private def gradingAxisLieEquiv {rank : ℕ} {u v : Fin rank → ℝ} (h : u = v) :
    originalGradedLevi rank u ≃ₗ⁅ℂ⁆ originalGradedLevi rank v :=
  LieEquiv.ofEq _ _ (congrArg
    (fun d : Fin rank → ℝ ↦ (originalGradedLevi rank d :
      Set (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin rank) ℝ))) h)

private theorem gradingAxisLieEquiv_val {rank : ℕ} {u v : Fin rank → ℝ}
    (h : u = v) (x : originalGradedLevi rank u) :
    (gradingAxisLieEquiv h x).val = x.val := by
  subst v
  rfl

private theorem gradingAxisLieEquiv_cartan {rank : ℕ} {u v : Fin rank → ℝ}
    (h : u = v) (x : originalNativeFullCartan rank) :
    gradingAxisLieEquiv h (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi rank u) x) =
      LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi rank v) x := by
  subst v
  rfl

private theorem zeroFactorCartanRestriction_axis {rank : ℕ} (u : Fin rank → ℝ)
    (x : originalNativeFullCartan rank) :
    zeroFactorCartanRestriction u x =
      originalFullCartanRestrictionLie (fun i ↦ (zeroFirstProductAxes u).symm (.inl i)) x := by
  rw [zeroFactorCartanRestriction, show (fun i ↦ (zeroFirstProductAxes u).symm (.inl i)) =
    contentLevelIndex u 0 from funext (zeroFirstProductAxes_zero u)]

private theorem firstProductLieEquiv_apply_pair {L M T : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M] [LieRing T] [LieAlgebra ℂ T]
    (a : L ≃ₗ⁅ℂ⁆ M) (x : L) (y : T) :
    firstProductLieEquiv (T := T) a (x, y) = (a x, y) := rfl

private theorem firstProductLieEquiv_symm_fst {L M T : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M] [LieRing T] [LieAlgebra ℂ T]
    (a : L ≃ₗ⁅ℂ⁆ M) (x : M × T) :
    ((firstProductLieEquiv (T := T) a).symm x).1 = a.symm x.1 := rfl

private def productLieEquiv {L M T U : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    [LieRing T] [LieAlgebra ℂ T] [LieRing U] [LieAlgebra ℂ U]
    (a : L ≃ₗ⁅ℂ⁆ M) (b : T ≃ₗ⁅ℂ⁆ U) : (L × T) ≃ₗ⁅ℂ⁆ (M × U) where
  __ := a.toLinearEquiv.prodCongr b.toLinearEquiv
  map_lie' {x y} := Prod.ext (a.map_lie x.1 y.1) (b.map_lie x.2 y.2)

private theorem productLieEquiv_apply_pair {L M T U : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    [LieRing T] [LieAlgebra ℂ T] [LieRing U] [LieAlgebra ℂ U]
    (a : L ≃ₗ⁅ℂ⁆ M) (b : T ≃ₗ⁅ℂ⁆ U) (x : L) (y : T) :
    productLieEquiv a b (x, y) = (a x, b y) := rfl

private theorem productLieEquiv_symm_fst {L M T U : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    [LieRing T] [LieAlgebra ℂ T] [LieRing U] [LieAlgebra ℂ U]
    (a : L ≃ₗ⁅ℂ⁆ M) (b : T ≃ₗ⁅ℂ⁆ U) (x : M × U) :
    ((productLieEquiv a b).symm x).1 = a.symm x.1 := rfl

private theorem productFirstRestriction
    {H G L M T U : Type*} [LieRing H] [LieAlgebra ℂ H] [LieRing G] [LieAlgebra ℂ G]
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    [LieRing T] [LieAlgebra ℂ T] [LieRing U] [LieAlgebra ℂ U]
    (B : (L × T) ≃ₗ⁅ℂ⁆ (M × U)) (F : (M × U) ≃ₗ⁅ℂ⁆ G) (axis : L ≃ₗ⁅ℂ⁆ M)
    (embed : H →ₗ⁅ℂ⁆ G) (restrict : H →ₗ⁅ℂ⁆ L)
    (hB : ∀ x, (B.symm x).1 = axis.symm x.1)
    (hF : ∀ x, axis (restrict x) = (F.symm (embed x)).1) :
    restrict = (LieHom.fst ℂ L T).comp ((B.trans F).symm.toLieHom.comp embed) := by
  apply LieHom.ext
  intro x
  change restrict x = ((B.trans F).symm (embed x)).1
  rw [LieEquiv.symm_trans, LieEquiv.trans_apply, hB, ← hF, LieEquiv.symm_apply_apply]

local notation "e" => zeroFirstProductAxes c
local notation "d" => signedContent μ
local notation "d₁" => d ∘ (e).symm ∘ Sum.inl
local notation "L₁" => originalGradedLevi r (signedContent ν)
local notation "L₂" => originalGradedLevi k (d ∘ (e).symm ∘ Sum.inr)

include hμ in
private theorem centralFineGrade_eq : signedContent ν = d₁ := by
  funext i
  rw [centralContentFactor_signedContent μ hμ]
  exact congrArg d (zeroFirstProductAxes_zero c i).symm

private theorem centralFineGrade_disjoint (i : Fin r) (j : Fin k) :
    |d₁ i| ≠ |(d ∘ (e).symm ∘ Sum.inr) j| :=
  (centralContentFactor_fine_axes_disjoint μ j i).symm

private def centralFineLeviAxisEquiv :
    L₁ ≃ₗ⁅ℂ⁆ originalGradedLevi r (d₁) :=
  gradingAxisLieEquiv (centralFineGrade_eq μ hμ)

/-- Splitting along the axes of the central cut gives a direct-product
decomposition of the ambient fine Levi. Its first factor is the
intrinsic fine Levi of the central symplectic group. -/
def centralContentFineLieEquiv : (L₁ × L₂) ≃ₗ⁅ℂ⁆ originalGradedLevi n d :=
  (firstProductLieEquiv (T := L₂) (centralFineLeviAxisEquiv μ hμ)).trans
    (contentLeviProductLieEquiv d (e) (centralFineGrade_disjoint μ))

/-- Both inclusions of the central fine Levi into the ambient
symplectic Lie algebra use the same original central axes. -/
theorem centralContentFineLieEquiv_include (x : L₁) :
    (centralContentFineLieEquiv μ hμ (x, 0)).val = (f) x.val := by
  change (centralContentFineLieEquiv μ hμ (x, 0)).val = (zeroFactorProductLieEquiv c (x.val, 0)).val
  rw [centralContentFineLieEquiv, zeroFactorProductLieEquiv, LieEquiv.trans_apply, LieEquiv.trans_apply,
    firstProductLieEquiv_apply_pair, firstProductLieEquiv_apply_pair]
  apply productLeviEquiv_first_val_eq
  exact (gradingAxisLieEquiv_val (centralFineGrade_eq μ hμ) x).trans
    (zeroGradeLieEquiv_val _ _ x.val).symm

/-- On the fine Levi, insertion of the central Cartan is the insertion
of the Cartan in the first direct factor. -/
theorem centralContentFineCartanInclusion_square :
    (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n d)).comp
        (zeroFactorCartanInclusion c) =
      (centralContentFineLieEquiv μ hμ).toLieHom.comp
        ((LieHom.inl ℂ L₁ L₂).comp
          (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (signedContent ν)))) := by
  apply LieHom.ext
  intro t
  apply Subtype.ext
  change (zeroFactorCartanInclusion c t).val =
    (centralContentFineLieEquiv μ hμ
      (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (signedContent ν)) t, 0)).val
  rw [centralContentFineLieEquiv_include]
  exact (centralFactor_Cartan_inclusion μ t).symm

/-- Restricting the ambient full Cartan to the central axes agrees with
projection to the Cartan of the intrinsic fine Levi. -/
theorem centralContentFineCartanRestriction_square :
    (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (signedContent ν))).comp
        (zeroFactorCartanRestriction c) =
      (LieHom.fst ℂ L₁ L₂).comp ((centralContentFineLieEquiv μ hμ).symm.toLieHom.comp
        (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n d))) := by
  unfold centralContentFineLieEquiv
  refine productFirstRestriction (firstProductLieEquiv (T := L₂) (centralFineLeviAxisEquiv μ hμ))
    (contentLeviProductLieEquiv d (e) (centralFineGrade_disjoint μ)) (centralFineLeviAxisEquiv μ hμ)
    _ _ (firstProductLieEquiv_symm_fst _) ?_
  intro t
  simp only [LieHom.comp_apply, centralFineLeviAxisEquiv, gradingAxisLieEquiv_cartan,
    zeroFactorCartanRestriction_axis]
  exact DFunLike.congr_fun
    (originalProductFirstCartanProjection_square d (e) (centralFineGrade_disjoint μ)) t

/-- The intermediate coarsening which groups the exterior axes and
retains the signed contents on the central interval. -/
def centralContentIntermediateValue (x : ℝ) : ℝ :=
  if 1 / 2 < x then 1 else if x < -1 / 2 then -1 else x

theorem centralContentIntermediateValue_monotone : Monotone centralContentIntermediateValue := by
  intro x y hxy
  unfold centralContentIntermediateValue
  split_ifs <;> linarith

theorem centralContentIntermediateValue_odd (x : ℝ) :
    centralContentIntermediateValue (-x) = -centralContentIntermediateValue x := by
  unfold centralContentIntermediateValue
  split_ifs <;> linarith

theorem centralContentValue_intermediate (x : ℝ) :
    centralContentValue (centralContentIntermediateValue x) = centralContentValue x := by
  unfold centralContentIntermediateValue centralContentValue
  split_ifs <;> linarith

/-- A proper central cut gives a nonzero intermediate grading as well. -/
theorem centralContentIntermediate_ne_zero (hc : c ≠ 0) :
    centralContentIntermediateValue ∘ d ≠ 0 := by
  intro hm
  apply hc
  funext i
  have hi : centralContentIntermediateValue (d i) = 0 := congrFun hm i
  change centralContentValue (d i) = 0
  rw [← centralContentValue_intermediate, hi]
  norm_num [centralContentValue]

private theorem centralContentIntermediateValue_of_exterior (x : ℝ)
    (hx : centralContentValue x ≠ 0) :
    centralContentIntermediateValue x = centralContentValue x := by
  unfold centralContentIntermediateValue centralContentValue at *
  split_ifs at * <;> simp_all

/-- The second factor, consisting of the exterior axes, has exactly
the same grading in the intermediate and final parabolics. -/
theorem centralContentIntermediate_exterior :
    centralContentIntermediateValue ∘ d ∘ (e).symm ∘ Sum.inr =
      c ∘ (e).symm ∘ Sum.inr := by
  funext i
  exact centralContentIntermediateValue_of_exterior _
    (zeroContentProductAxes_nonzero c i)

include hμ in
/-- On the central axes the intermediate grading is the intrinsic fine
grading of the central representation. -/
theorem centralContentIntermediate_central :
    centralContentIntermediateValue ∘ d ∘ (e).symm ∘ Sum.inl = signedContent ν := by
  funext i
  change centralContentIntermediateValue (d ((e).symm (.inl i))) = signedContent ν i
  rw [zeroFirstProductAxes_zero, centralContentFactor_signedContent μ hμ]
  have h : centralContentValue (d (ax i)) = 0 := contentLevelIndex_level c 0 i
  unfold centralContentIntermediateValue centralContentValue at *
  split_ifs at * <;> simp_all

local notation "m" => centralContentIntermediateValue ∘ d

theorem centralIntermediateGrade_disjoint (i : Fin r) (j : Fin k) :
    |m ((e).symm (.inl i))| ≠ |m ((e).symm (.inr j))| := by
  intro h
  have he : |centralContentValue (m ((e).symm (.inl i)))| =
      |centralContentValue (m ((e).symm (.inr j)))| := by
    rcases abs_eq_abs.mp h with h | h
    · rw [h]
    · rw [h, centralContentValue_odd, abs_neg]
  change |centralContentValue (centralContentIntermediateValue (d ((e).symm (.inl i))))| =
    |centralContentValue (centralContentIntermediateValue (d ((e).symm (.inr j))))| at he
  rw [centralContentValue_intermediate, centralContentValue_intermediate] at he
  exact zeroFirstProductAxes_abs_disjoint c i j he

private def centralIntermediateAxisEquiv : L₁ ≃ₗ⁅ℂ⁆
    originalGradedLevi r (m ∘ (e).symm ∘ Sum.inl) :=
  gradingAxisLieEquiv (centralContentIntermediate_central μ hμ).symm

private def exteriorIntermediateAxisEquiv : S ≃ₗ⁅ℂ⁆
    originalGradedLevi k (m ∘ (e).symm ∘ Sum.inr) :=
  LieEquiv.ofEq _ _ (congrArg (fun d' : Fin k → ℝ ↦
    (originalGradedLevi k d' : Set (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin k) ℝ)))
    (centralContentIntermediate_exterior μ).symm)

private def centralIntermediateAxisProductEquiv : (L₁ × S) ≃ₗ⁅ℂ⁆
    (originalGradedLevi r (m ∘ (e).symm ∘ Sum.inl) ×
      originalGradedLevi k (m ∘ (e).symm ∘ Sum.inr)) :=
  productLieEquiv (centralIntermediateAxisEquiv μ hμ) (exteriorIntermediateAxisEquiv μ)

/-- The intermediate Levi is the product of the intrinsic central fine
Levi and the final exterior Levi, on the original axis sets. -/
def centralContentIntermediateLieEquiv : (L₁ × S) ≃ₗ⁅ℂ⁆ originalGradedLevi n m :=
  (centralIntermediateAxisProductEquiv μ hμ).trans
    (contentLeviProductLieEquiv m (e) (centralIntermediateGrade_disjoint μ))

/-- Inclusion of the central fine Lie algebra in the intermediate Levi
uses exactly the original central defining axes. -/
theorem centralContentIntermediateLieEquiv_include (x : L₁) :
    (centralContentIntermediateLieEquiv μ hμ (x, 0)).val = (f) x.val := by
  change (centralContentIntermediateLieEquiv μ hμ (x, 0)).val =
    (zeroFactorProductLieEquiv c (x.val, 0)).val
  rw [centralContentIntermediateLieEquiv, zeroFactorProductLieEquiv,
    LieEquiv.trans_apply, LieEquiv.trans_apply, centralIntermediateAxisProductEquiv,
    productLieEquiv_apply_pair, firstProductLieEquiv_apply_pair, map_zero]
  apply productLeviEquiv_first_val_eq
  exact (gradingAxisLieEquiv_val (centralContentIntermediate_central μ hμ).symm x).trans
    (zeroGradeLieEquiv_val _ _ x.val).symm

theorem centralContentIntermediateCartanInclusion_square :
    (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n m)).comp
        (zeroFactorCartanInclusion c) =
      (centralContentIntermediateLieEquiv μ hμ).toLieHom.comp
        ((LieHom.inl ℂ L₁ S).comp
          (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (signedContent ν)))) := by
  apply LieHom.ext
  intro t
  apply Subtype.ext
  change (zeroFactorCartanInclusion c t).val =
    (centralContentIntermediateLieEquiv μ hμ
      (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (signedContent ν)) t, 0)).val
  rw [centralContentIntermediateLieEquiv_include]
  exact (centralFactor_Cartan_inclusion μ t).symm

theorem centralContentIntermediateCartanRestriction_square :
    (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (signedContent ν))).comp
        (zeroFactorCartanRestriction c) =
      (LieHom.fst ℂ L₁ S).comp ((centralContentIntermediateLieEquiv μ hμ).symm.toLieHom.comp
        (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n m))) := by
  unfold centralContentIntermediateLieEquiv centralIntermediateAxisProductEquiv
  refine productFirstRestriction
    (productLieEquiv (centralIntermediateAxisEquiv μ hμ) (exteriorIntermediateAxisEquiv μ))
    (contentLeviProductLieEquiv m (e) (centralIntermediateGrade_disjoint μ))
    (centralIntermediateAxisEquiv μ hμ) _ _ (productLieEquiv_symm_fst _ _) ?_
  intro t
  simp only [LieHom.comp_apply, centralIntermediateAxisEquiv, gradingAxisLieEquiv_cartan,
    zeroFactorCartanRestriction_axis]
  exact DFunLike.congr_fun
    (originalProductFirstCartanProjection_square m (e) (centralIntermediateGrade_disjoint μ)) t

/-- A root in the relative nilradical from the intermediate parabolic
to the central cut has both of its signed axes in the retained
interval. In particular this stage has no exterior relative roots. -/
theorem centralContentIntermediate_relativeRoot_axes
    (α : (originalNativeFullCartan n).root)
    (h₀ : (α.1 (originalNativeFullCartanParameter n c)).re = 0)
    (h₁ : 0 < (α.1 (originalNativeFullCartanParameter n
      (centralContentIntermediateValue ∘ d))).re) :
    ∃ p q : Fin n ⊕ Fin n,
      (∀ z : Fin n → ℝ, (α.1 (originalNativeFullCartanParameter n z)).re =
        signedRealDiagonal z p - signedRealDiagonal z q) ∧
      Sum.elim id id p ∈ centralIndices μ ∧ Sum.elim id id q ∈ centralIndices μ := by
  obtain ⟨p, q, _, he⟩ := originalNativeFull_root_real_coordinates n α
  let t := signedRealDiagonal d
  have hEq : centralContentValue (t p) = centralContentValue (t q) := by
    rw [he, signedRealDiagonal_comp_odd centralContentValue centralContentValue_odd,
      signedRealDiagonal_comp_odd centralContentValue centralContentValue_odd] at h₀
    exact sub_eq_zero.mp h₀
  have hlt : centralContentIntermediateValue (t q) < centralContentIntermediateValue (t p) := by
    rw [he, signedRealDiagonal_comp_odd centralContentIntermediateValue
      centralContentIntermediateValue_odd, signedRealDiagonal_comp_odd centralContentIntermediateValue
      centralContentIntermediateValue_odd] at h₁
    exact sub_pos.mp h₁
  have hp : centralContentValue (t p) = 0 := by
    by_contra hn
    have hq : centralContentValue (t q) ≠ 0 := hEq ▸ hn
    apply hlt.ne
    rw [centralContentIntermediateValue_of_exterior _ hq,
      centralContentIntermediateValue_of_exterior _ hn, hEq]
  have hmem (p : Fin n ⊕ Fin n) (h : centralContentValue (t p) = 0) :
      Sum.elim id id p ∈ centralIndices μ := by
    rw [← centralContentValue_zero_set μ]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases p with
    | inl i => exact h
    | inr i =>
        change centralContentValue (-d i) = 0 at h
        rw [centralContentValue_odd, neg_eq_zero] at h
        exact h
  exact ⟨p, q, he, hmem p hp, hmem q (hEq.symm.trans hp)⟩

end ClassicalFPP.SectionFour
