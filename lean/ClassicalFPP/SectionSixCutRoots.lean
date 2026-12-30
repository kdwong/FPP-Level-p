import ClassicalFPP.RowCut
import ClassicalFPP.NegativeGradingRoot
import ClassicalFPP.NegativeRoot
import ClassicalFPP.SectionSixSignedPairing
import ClassicalFPP.SectionSixParameters

/-! Grading an upper interval of orthogonal contents. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix

section Root
variable {J I T N : Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup N] [Module ℂ N]
  (R : RootPairing J ℂ (Dual ℂ T) N) [R.IsRootSystem]
  {H₀ H : T} {t : ℝ} {c : I → ℝ}

variable [Finite J] [Fintype I] [DecidableEq I] {E : Type*}
  (e : Basis I ℂ (Dual ℂ T)) (he : Set.range R.root = compactRowCoordinateRoots E e)
  (cut : ∀ i, e i H = if t ≤ c i then 1 else 0)

include he cut in
/-- Every radical coroot pairs positively with the shifted parameter.
This also covers the two simple factors of type D₂. -/
theorem orthogonal_cut_good (x : Dual ℂ T) {h ℓ : ℝ}
    (hh : 0 < h) (hlt : ℓ < h)
    (high : ∀ i, t ≤ c i → h ≤ (e.repr x i).re)
    (low : ∀ i, c i < t → |(e.repr x i).re| ≤ ℓ)
    (β : J) (hp : 0 < (R.root β H).re) :
    0 < (R.coroot' β x).re := by
  have hm : R.root β ∈ compactRowCoordinateRoots E e := he ▸ Set.mem_range_self β
  rcases hm.2 with ⟨_, i, hβ | hβ⟩ | ⟨i, j, hij, hβ | hβ | hβ⟩
  · rw [complex_orthogonal_short_corootFunctional R E e he β i hβ]
    have hi : t ≤ c i := by
      by_contra h
      simp [hβ, cut, h] at hp
    simp only [two_smul, LinearMap.add_apply, Complex.add_re, Basis.coord_apply]
    linarith [high i hi]
  · simp only [hβ, LinearMap.neg_apply, cut] at hp
    split_ifs at hp <;> norm_num at hp
  · rw [complex_orthogonal_difference_corootFunctional R E e he β i j hij hβ,
      LinearMap.sub_apply, Complex.sub_re, Basis.coord_apply, Basis.coord_apply]
    simp only [hβ, LinearMap.sub_apply, cut] at hp
    split_ifs at hp with hi hj <;> norm_num at hp
    linarith [high i hi, (abs_le.mp (low j (lt_of_not_ge hj))).2]
  · rw [complex_orthogonal_sum_corootFunctional R E e he β i j hij hβ,
      LinearMap.add_apply, Complex.add_re, Basis.coord_apply, Basis.coord_apply]
    simp only [hβ, LinearMap.add_apply, cut] at hp
    by_cases hi : t ≤ c i <;> by_cases hj : t ≤ c j
    · linarith [high i hi, high j hj]
    · linarith [high i hi, (abs_le.mp (low j (lt_of_not_ge hj))).1]
    · linarith [high j hj, (abs_le.mp (low i (lt_of_not_ge hi))).1]
    simp [hi, hj] at hp
  simp only [hβ, LinearMap.neg_apply, LinearMap.add_apply, cut] at hp
  split_ifs at hp <;> norm_num at hp

end Root

end ClassicalFPP.SectionSix
