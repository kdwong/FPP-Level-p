import ClassicalFPP.PairedRowCoordinates
import Mathlib.LinearAlgebra.RootSystem.Defs

/-! The indicator of an upper interval of nonnegative coordinates has
real root values and retains every weakly positive root. -/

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

end Root
end ClassicalFPP.SectionSix
