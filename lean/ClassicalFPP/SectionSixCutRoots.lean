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

/-- A nonzero grading with real root values takes a negative value on
a root, since the roots span the full dual. -/
theorem exists_negative_root_of_grading (hr : ∀ β, (R.root β H).im = 0)
    (f : Dual ℂ T) (hf : f H ≠ 0) : ∃ β, (R.root β H).re < 0 := by
  let _ := R.indexNeg
  by_contra! hn
  have hz (β : J) : R.root β H = 0 := by
    have h := hn (-β)
    rw [show R.root (-β) = -R.root β from R.root_eq_neg_iff.mpr rfl,
      LinearMap.neg_apply, Complex.neg_re] at h
    exact Complex.ext ((neg_nonneg.mp h).antisymm (hn β)) (hr β)
  have hs : f ∈ Submodule.span ℂ (Set.range R.root) := by
    rw [RootPairing.IsRootSystem.span_root_eq_top]
    trivial
  apply hf
  clear hf
  induction hs using Submodule.span_induction with
  | mem y hy => obtain ⟨β, rfl⟩ := hy; exact hz β
  | zero => rfl
  | add y z _ _ h₁ h₂ => rw [LinearMap.add_apply, h₁, h₂, add_zero]
  | smul a y _ h => rw [LinearMap.smul_apply, h, smul_zero]

variable [Finite J] [Fintype I] [DecidableEq I] {E : Type*}
  (e : Basis I ℂ (Dual ℂ T)) (he : Set.range R.root = compactRowCoordinateRoots E e)
  (cut : ∀ i, e i H = if t ≤ c i then 1 else 0)

omit [R.IsRootSystem] [Finite J] [Fintype I] [DecidableEq I] in
include he cut in
theorem orthogonal_cut_real (β : J) : (R.root β H).im = 0 := by
  have h : R.root β ∈ compactRowCoordinateRoots E e := he ▸ Set.mem_range_self β
  rcases h.2 with ⟨_, i, hβ | hβ⟩ | ⟨i, j, _, hβ | hβ | hβ⟩ <;>
    rw [hβ] <;> simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, cut] <;>
    split_ifs <;> norm_num

omit [R.IsRootSystem] [Finite J] [Fintype I] [DecidableEq I] in
include he cut in
theorem orthogonal_cut_nonnegative (ht : 0 < t) (hn : ∀ i, 0 ≤ c i)
    (h₀ : ∀ i, (e i H₀).re = c i) (β : J) (hb : 0 ≤ (R.root β H₀).re) :
    0 ≤ (R.root β H).re := by
  have h : R.root β ∈ compactRowCoordinateRoots E e := he ▸ Set.mem_range_self β
  rcases h.2 with ⟨_, i, hβ | hβ⟩ | ⟨i, j, _, hβ | hβ | hβ⟩ <;>
    rw [hβ] at hb ⊢ <;>
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply,
      Complex.add_re, Complex.sub_re, Complex.neg_re, h₀, cut] at hb ⊢ <;>
    split_ifs <;> norm_num <;> first | linarith [hn i, hn j] | linarith [hn i]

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

theorem negative_root_proper {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L] (C : PositiveCartan L) (H : C.h)
    (a : C.h.root) (ha : (a.1 H).re < 0) :
    nonnegativeRootSubalgebra C.h H ≠ ⊤ := by
  intro ht
  have hd := (isCompl_positive_nonpositive_rootSubalgebra C.h (-H)).disjoint
  rw [neg_neg, ht, LieSubalgebra.top_toSubmodule, disjoint_iff, inf_eq_left.mpr le_top] at hd
  have hr : 0 < ((a.1.toLinear : Dual ℂ C.h) (-H)).re := by
    rw [map_neg, Complex.neg_re]
    exact neg_pos.mpr ha
  have hle : (rootSpace C.h (a.1 : C.h → ℂ)).toSubmodule ≤
      (positiveRootSubalgebra C.h (-H)).toSubmodule := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    exact le_iSup_of_le a.1.toLinear (le_iSup_of_le hr le_rfl)
  exact a.1.genWeightSpace_ne_bot' (LieSubmodule.toSubmodule_injective
    (bot_unique (hle.trans_eq hd)))

end ClassicalFPP.SectionSix
