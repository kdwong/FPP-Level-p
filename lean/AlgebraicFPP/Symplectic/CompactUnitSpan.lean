import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Choose

/-! Linear maps on a matrix subspace spanned by matrix units. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.PolarRestriction

variable {I U V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

theorem agree_on_matrix_units (m : U →ₗ[ℂ] Matrix I I ℂ) (hm : Function.Injective m)
    (f g : U →ₗ[ℂ] V) (x : U)
    (h : ∀ i k, m x i k ≠ 0 → ∃ y, m y = single i k 1 ∧ f y = g y) :
    f x = g x := by
  have hs (i k : I) : ∃ y, m y = single i k (m x i k) ∧ f y = g y := by
    by_cases he : m x i k = 0
    · exact ⟨0,by simp [he],by simp⟩
    obtain ⟨y,hy,hy'⟩ := h i k he
    refine ⟨m x i k • y,?_,?_⟩
    · rw [map_smul,hy,Matrix.smul_single,smul_eq_mul,mul_one]
    · rw [map_smul,map_smul,hy']
  choose y hy hf using hs
  have hx : x = ∑ i, ∑ k, y i k := by
    apply hm
    simp only [map_sum,hy]
    exact matrix_eq_sum_single (m x)
  rw [hx]
  simp only [map_sum,hf]

end ClassicalFPP.PolarRestriction
