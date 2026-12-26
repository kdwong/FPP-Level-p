import ClassicalFPP.DominantCharacter

noncomputable section

namespace ClassicalFPP

open scoped Classical in
/-- The half-sum of the positive roots is strictly dominant. -/
theorem pairing_positive_halfSum
    {I M N : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N]
    (R : RootPairing I ℂ M N) [R.IsCrystallographic] [R.IsReduced]
    (B : R.Base) (i : I) (hi : B.IsPos i) :
    0 < (R.coroot' i ((1 / 2 : ℂ) • ∑ j ∈ Finset.univ.filter B.IsPos, R.root j)).re := by
  let ρ := (1 / 2 : ℂ) • ∑ j ∈ Finset.univ.filter B.IsPos, R.root j
  have hip := (B.isPos_flip_iff R i).mpr hi
  have hs (j : I) (hj : j ∈ B.support) : 0 < (R.coroot' j ρ).re := by
    rw [show R.coroot' j ρ = 1 from simple_coroot_complex_halfSum R B j hj]
    norm_num
  refine hip.induction_on_add (p := fun j ↦ 0 < (R.coroot' j ρ).re) hs ?_
  intro j k l he hj hk
  change R.coroot l = R.coroot j + R.coroot k at he
  change 0 < (R.toLinearMap ρ (R.coroot l)).re
  rw [he, map_add, Complex.add_re]
  exact add_pos hj (hs k hk)

end ClassicalFPP
