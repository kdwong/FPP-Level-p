import ClassicalFPP.SectionFourCentralCutParameter
import ClassicalFPP.SectionFourOriginalPositiveCartanMap

/-! The positive roots on a symplectic factor in the inherited order. -/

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

namespace Retained
variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => contentLevelIndex c 0
variable (ν : Fin (contentLevelIndexSet c 0).card → ℤ) (hν : Antitone ν)
  (hs : ∀ i, site ν i = site μ (contentLevelIndex c 0 i))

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

include hμ hν hs in
/-- The intrinsic and inherited choices of positive roots on the
retained factor give the same order on its signed defining axes. -/
theorem signed_order (a b : Fin r ⊕ Fin r) :
    signedRealDiagonal (originalLowestPositiveVector ν) a <
      signedRealDiagonal (originalLowestPositiveVector ν) b ↔
    signedRealDiagonal (originalLowestPositiveVector μ) (Sum.map ax ax a) <
      signedRealDiagonal (originalLowestPositiveVector μ) (Sum.map ax ax b) := by
  have hord (i j : Fin r) : originalLowestPositiveVector ν i < originalLowestPositiveVector ν j ↔
      originalLowestPositiveVector μ (ax i) < originalLowestPositiveVector μ (ax j) := by
    rw [(originalLowestPositiveVector_strictAnti ν (hν)).lt_iff_gt,
      (originalLowestPositiveVector_strictAnti μ hμ).lt_iff_gt, (ax).lt_iff_lt]
  have hsum (i j : Fin r) :
      (0 < originalLowestPositiveVector ν i + originalLowestPositiveVector ν j ↔
        0 < originalLowestPositiveVector μ (ax i) + originalLowestPositiveVector μ (ax j)) ∧
      (originalLowestPositiveVector ν i + originalLowestPositiveVector ν j < 0 ↔
        originalLowestPositiveVector μ (ax i) + originalLowestPositiveVector μ (ax j) < 0) := by
    obtain ⟨hp, hn⟩ := positiveVector_sum_signs ν i j
    obtain ⟨hp', hn'⟩ := positiveVector_sum_signs μ (ax i) (ax j)
    rw [hs i, hs j] at hp hn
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

theorem inclusion_injective : Function.Injective (f) := by
  intro u v h
  have he : (E) (u, 0) = (E) (v, 0) := Subtype.ext h
  exact congrArg Prod.fst ((E).injective he)

theorem Cartan_inclusion (H : originalNativeFullCartan r) :
    (f) H.val = (zeroFactorCartanInclusion c H).val :=
  (congrArg (fun X : originalGradedLevi n c ↦ X.val)
    (DFunLike.congr_fun (zeroFactorCartanInclusion_square c) H)).symm

theorem Cartan_bracket (H : originalNativeFullCartan n) (x : g₀) :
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

include hμ hν hs in
/-- Inclusion of the actual central Lie factor identifies its positive
root subalgebra with the intersection with the original positive root
subalgebra. -/
theorem positive_iff (x : g₀) :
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
    simpa only [Complex.sub_re, hr, ha, sub_pos] using signed_order μ hμ c ν hν hs b a
  exact originalPositiveCartanMap_mem_iff (originalLowestPositiveVector ν)
    (originalLowestPositiveVector μ) (f) (inclusion_injective c)
    (zeroFactorCartanInclusion c) R (Cartan_inclusion c)
    (Cartan_bracket c) hsign x

end Retained

end ClassicalFPP.SectionFour
