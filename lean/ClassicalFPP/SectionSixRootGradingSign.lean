import ClassicalFPP.SectionSixCompactRootCoordinates
import ClassicalFPP.SectionSixRealWeightCoordinates

/-! The metric sign on every restricted orthogonal root. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix

variable {I E V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

/-- Only the two coordinates occurring in a long root contribute.
Equal diagonal entries suffice in type D of rank two. -/
theorem restricted_root_sign
    (e : I → V) (B : LinearMap.BilinForm ℝ V)
    (hs : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hd : ∀ i j, B (e i) (e i) = B (e j) (e j))
    (hoff : Nonempty E ∨ 3 ≤ Fintype.card I → ∀ i j, i ≠ j → B (e i) (e j) = 0)
    (g : V →ₗ[ℝ] ℝ) (x : V) (hx : x ∈ compactRowCoordinateRoots E e) :
    0 ≤ B (∑ i, g (e i) • e i) x ↔ 0 ≤ g x := by
  let u := ∑ i, g (e i) • e i
  have hsum (w : V) : B u w = ∑ i, g (e i) * B (e i) w := by
    simp only [u, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have short (he : Nonempty E) (i : I) :
      B u (e i) = g (e i) * B (e i) (e i) := by
    rw [hsum, Finset.sum_eq_single i]
    · intro j _ hji
      rw [hoff (.inl he) j i hji, mul_zero]
    · simp
  have pair (i j : I) (hij : i ≠ j) (w : V)
      (hw : ∀ k, k ≠ i → k ≠ j → B (e k) (e i) = 0 → B (e k) (e j) = 0 → B (e k) w = 0) :
      B u w = g (e i) * B (e i) w + g (e j) * B (e j) w := by
    rw [hsum, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset I)) ?_,
      Finset.sum_pair hij]
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hc : 3 ≤ Fintype.card I := by
      have h := Finset.card_le_univ ({k, i, j} : Finset I)
      simpa [hk.1, hk.2, hij] using h
    rw [hw k hk.1 hk.2 (hoff (.inr hc) k i hk.1) (hoff (.inr hc) k j hk.2), mul_zero]
  have long (i j : I) (hij : i ≠ j) :
      2 * B u (e i - e j) = g (e i - e j) * B (e i - e j) (e i - e j) ∧
      2 * B u (e i + e j) = g (e i + e j) * B (e i + e j) (e i + e j) := by
    constructor
    · rw [pair i j hij _ (by intros; simp_all only [map_sub, sub_zero])]
      simp only [map_sub, LinearMap.sub_apply, hd i j, hs.eq (e j) (e i)]
      ring
    · rw [pair i j hij _ (by intros; simp_all only [map_add, add_zero])]
      simp only [map_add, LinearMap.add_apply, hd i j, hs.eq (e j) (e i)]
      ring
  have hpos := hp x hx.1
  change 0 ≤ B u x ↔ _
  rcases hx.2 with ⟨he, i, rfl | rfl⟩ | ⟨i, j, hij, hw⟩
  · rw [short he, mul_nonneg_iff_of_pos_right hpos]
  · simp only [map_neg, LinearMap.neg_apply, neg_neg] at hpos
    rw [map_neg, short he, map_neg, ← neg_mul, mul_nonneg_iff_of_pos_right hpos]
  · have he : 2 * B u x = g x * B x x := by
      rcases hw with rfl | rfl | rfl
      · exact (long i j hij).1
      · exact (long i j hij).2
      · simp only [map_neg, LinearMap.neg_apply, neg_neg, mul_neg, neg_mul, (long i j hij).2]
    rw [← mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num), he,
      mul_nonneg_iff_of_pos_right hpos]

theorem realCoordinateWeightMap_sum [Module ℂ V] [IsScalarTower ℝ ℂ V] [DecidableEq I]
    (e : Basis I ℂ V) (c : I → ℝ) :
    realCoordinateWeightMap e c = ∑ i, c i • e i := by
  have h := e.sum_repr (realCoordinateWeightMap e c)
  refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [realCoordinateWeightMap_coefficients]
  exact IsScalarTower.algebraMap_smul ℂ (c i) (e i)

end ClassicalFPP.SectionSix
