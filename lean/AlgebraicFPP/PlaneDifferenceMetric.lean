import ClassicalFPP.SectionSixRootGradingSign
import ClassicalFPP.SectionSixOriginalCoordinateMetric
import ClassicalFPP.ComponentCost

/-! Comparison along differences of two plane weights.
The rank two case requires only equality of the two diagonal entries. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix

variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (e : Basis I ℂ V) (B : LinearMap.BilinForm ℝ V)
  (hs : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v)
  (hd : ∀ i j, B (e i) (e i) = B (e j) (e j))
  (ho : 3 ≤ Fintype.card I → ∀ i j, i ≠ j → B (e i) (e j) = 0)

include hs hp hd ho in
theorem plane_difference_metric (i j : I) (h : i ≠ j) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : I → ℝ,
      B (realCoordinateWeightMap e x) (e i - e j) = c * (x i - x j) := by
  have hpos := hp (e i - e j) (sub_ne_zero.mpr (e.injective.ne h))
  refine ⟨B (e i - e j) (e i - e j) / 2,half_pos hpos,fun x ↦ ?_⟩
  rw [realCoordinateWeightMap_sum,map_sum,LinearMap.sum_apply,
    ← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset I)) ?_,Finset.sum_pair h]
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_sub,LinearMap.sub_apply,
      hd i j,hs.eq (e j) (e i)]
    ring
  intro k _ hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  have hc : 3 ≤ Fintype.card I := by
    have hcard := Finset.card_le_univ ({k,i,j} : Finset I)
    simpa [hk.1,hk.2,h] using hcard
  rw [map_smul,LinearMap.smul_apply,map_sub,ho hc k i hk.1,ho hc k j hk.2,sub_zero,smul_zero]

include hs hp hd ho in
theorem plane_cost_comparison (r : J ↪ I)
    (x : I → ℝ) (v w : J → ℝ) (t : ℝ) (hx : ∀ j, x (r j) = v j + t)
    (ht : ∑ j, (w j - v j) = 0)
    (hn : let u := realCoordinateWeightMap e x
          let d := ∑ j, (w j - v j) • e (r j)
          B u u ≤ B (u + d) (u + d)) :
    ∑ j, v j ^ 2 ≤ ∑ j, w j ^ 2 := by
  let y : I → ℝ := x + ∑ j, (w j - v j) • (Pi.single (r j) 1 : I → ℝ)
  have hy : realCoordinateWeightMap e y =
      realCoordinateWeightMap e x + ∑ j, (w j - v j) • e (r j) := by
    simp only [y,map_add,map_sum,map_smul,realCoordinateWeightMap_single]
  refine ComponentMetric.compare_cost B hs (fun j ↦ e (r j))
    (fun z j ↦ z (r j)) (realCoordinateWeightMap e) ?_
    (fun i j hij ↦ plane_difference_metric e B hs hp hd ho (r i) (r j) (r.injective.ne hij))
    x y v w (-t) (fun i ↦ (hx i).trans (sub_neg_eq_add _ _).symm) ?_ ht ?_ ?_
  · intro i
    exact ⟨Pi.single (r i) 1,Pi.single_eq_same _ _,
      fun j hij ↦ Pi.single_eq_of_ne (r.injective.ne hij.symm) _⟩
  · intro i
    simp only [y,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hx]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,mul_one]
      ring
    · intro j _ hji
      rw [Pi.single_eq_of_ne (r.injective.ne hji.symm),mul_zero]
    · simp
  · rw [hy,add_sub_cancel_left]
  rw [hy]
  exact hn

end ClassicalFPP.SectionSix
