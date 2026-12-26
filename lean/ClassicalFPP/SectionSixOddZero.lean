import ClassicalFPP.SectionSixComplexCoroots
import ClassicalFPP.DominantCharacter

/-! The extra sign in odd--odd signature and the vanishing of a coordinate. -/

noncomputable section
open Module LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix

variable {I J V N : Type*} [Fintype I] [DecidableEq I]

private theorem prod_eq_two_places {i j : I} (hij : i ≠ j) (f g : I → ℂ)
    (h : f i * f j = g i * g j)
    (he : ∀ k, k ≠ i → k ≠ j → f k = g k) : ∏ k, f k = ∏ k, g k := by
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset I).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ f hi, ← Finset.mul_prod_erase _ g hi,
    ← Finset.mul_prod_erase _ f hj, ← Finset.mul_prod_erase _ g hj, ← mul_assoc,
    ← mul_assoc, h]
  congr 1
  refine Finset.prod_congr rfl (fun k hk ↦ ?_)
  exact he k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1

variable [Finite J] [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]
  (R : RootPairing J ℂ V N) [R.IsRootSystem]
  (e : Basis I ℂ V) {E : Type*} [IsEmpty E]
  (he : Set.range R.root = compactRowCoordinateRoots E e)

include he in
private theorem prod_reflection (α : J) (x : V) :
    ∏ k, e.repr (R.reflection α x) k = ∏ k, e.repr x k := by
  let _ := R.indexNeg
  have hm : R.root α ∈ compactRowCoordinateRoots E e := he ▸ Set.mem_range_self α
  rcases hm.2 with ⟨h, _⟩ | ⟨i, j, hij, hα⟩
  · exact isEmptyElim h.some
  have sum_case (β : J) (hb : R.root β = e i + e j) :
      ∏ k, e.repr (R.reflection β x) k = ∏ k, e.repr x k := by
    rw [R.reflection_apply, complex_orthogonal_sum_corootFunctional R E e he β i j hij hb, hb]
    apply prod_eq_two_places hij
    · simp [Basis.coord_apply, hij, hij.symm, mul_comm]
    intro k hki hkj
    simp [hki, hkj]
  rcases hα with hα | hα | hα
  · rw [R.reflection_apply, complex_orthogonal_difference_corootFunctional R E e he α i j hij hα, hα]
    apply prod_eq_two_places hij
    · simp [Basis.coord_apply, hij, hij.symm, mul_comm]
    intro k hki hkj
    simp [hki, hkj]
  · exact sum_case α hα
  have hn : R.root (-α) = -R.root α := R.root_eq_neg_iff.mpr rfl
  have hc : R.coroot' (-α) x = -R.coroot' α x := by
    change R.toLinearMap x (R.coroot (-α)) = -R.toLinearMap x (R.coroot α)
    rw [show R.coroot (-α) = -R.coroot α from R.coroot_eq_neg_iff.mpr rfl, map_neg]
  have h := sum_case (-α) (by rw [hn, hα, neg_neg])
  rw [R.reflection_apply, hn, hc, neg_smul, smul_neg, neg_neg, ← R.reflection_apply] at h
  exact h

include he in
/-- The product of the signed coordinates is invariant under the actual
type D Weyl group. -/
theorem typeD_product_weyl (w : R.weylGroup) (x : V) :
    ∏ k, e.repr (w.val.weightEquiv R R x) k = ∏ k, e.repr x k := by
  change ∏ k, e.repr (w • x) k = _
  revert x
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction with
  | mem i => exact prod_reflection R e he i
  | one => intro x; rfl
  | mul g h hg hh ihg ihh =>
    intro x
    rw [← Submonoid.mk_mul_mk _ _ _ hg hh, mul_smul, ihg, ihh]

include he in
/-- A single change of sign can be a Weyl conjugacy only when some
coordinate vanishes. No regularity is required. -/
theorem odd_sign_zero (x : V) (i : I) (w : R.weylGroup)
    (hw : ∀ j, e.repr (w.val.weightEquiv R R x) j =
      if j = i then -e.repr x j else e.repr x j) :
    ∃ j, e.repr x j = 0 := by
  have hp := typeD_product_weyl R e he w x
  have heq : (∏ j, e.repr (w.val.weightEquiv R R x) j) = -(∏ j, e.repr x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ e.repr x j) (Finset.mem_univ i),
      hw, if_pos rfl, neg_mul]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hw, if_neg (Finset.mem_erase.mp hj).1]
  rw [hp] at heq
  by_contra! hn
  have ht : (∏ j, e.repr x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hn j
  apply ht
  linear_combination heq / 2

end ClassicalFPP.SectionSix
