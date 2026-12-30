import ClassicalFPP.ComponentMetric

/-! Restriction of the shifted norm to one unitary summand. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP.ComponentMetric

variable {I U : Type} {V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V]

/-- On a translate of the hyperplane of coordinate sum zero the
ambient norm orders the weights by the ordinary unitary norm. -/
theorem compare_cost (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm)
    (e : I → V) (f : U → I → ℝ) (ι : U → V)
    (ht : ∀ i : I, ∃ x : U, f x i = 1 ∧ ∀ j, i ≠ j → f x j = 0)
    (hr : ∀ i j, i ≠ j → ∃ c : ℝ, 0 < c ∧
      ∀ x, B (ι x) (e i - e j) = c * (f x i - f x j))
    (x y : U) (v w : I → ℝ) (u : ℝ)
    (hx : ∀ i, f x i = v i - u) (hy : ∀ i, f y i = w i - u)
    (hm : ∑ i, (w i - v i) = 0)
    (he : ι y - ι x = ∑ i, (w i - v i) • e i)
    (hn : B (ι x) (ι x) ≤ B (ι y) (ι y)) : ∑ i, v i ^ 2 ≤ ∑ i, w i ^ 2 := by
  obtain ⟨c,hc,h⟩ := common_scale f (fun z i ↦ B (ι z) (e i)) ht
    (fun i j hij ↦ by simpa only [map_sub] using hr i j hij)
  have ha (z : U) : B (ι z) (ι y - ι x) = c * ∑ i, (w i - v i) * f z i := by
    conv_lhs => rw [he,map_sum]
    simp only [map_smul,smul_eq_mul]
    exact sum_of_differences _ _ _ _ (h z) hm
  have hb : 0 ≤ B (ι y) (ι y - ι x) + B (ι x) (ι y - ι x) := by
    rw [map_sub,map_sub,hs.eq (ι y) (ι x)]
    linarith
  rw [ha,ha,← mul_add,← Finset.sum_add_distrib] at hb
  have hd (i : I) :
      (w i - v i) * f y i + (w i - v i) * f x i =
      w i ^ 2 - v i ^ 2 - (w i - v i) * (2 * u) := by rw [hx,hy]; ring
  simp only [hd,Finset.sum_sub_distrib,← Finset.sum_mul] at hb
  rw [Finset.sum_sub_distrib] at hm
  rw [hm,zero_mul,sub_zero] at hb
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hb hc)

end ClassicalFPP.ComponentMetric
