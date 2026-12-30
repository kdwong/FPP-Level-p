import SharedGK.Modules.Basic
import Mathlib.Algebra.Module.Submodule.Union

/-! A finite family of distinct linear functionals can be separated at one vector. -/

noncomputable section

namespace ClassicalFPP

variable {K V ι : Type*} [Field K] [Infinite K]
  [AddCommGroup V] [Module K V] [Finite ι]

/-- Distinct members of a finite family of linear functionals have
pairwise distinct values at one common vector. -/
theorem exists_injective_evaluation_of_injective
    (f : ι → Module.Dual K V) (hf : Function.Injective f) :
    ∃ x : V, Function.Injective (fun i : ι => f i x) := by
  let D : {p : ι × ι // p.1 ≠ p.2} → Module.Dual K V :=
    fun p => f p.1.1 - f p.1.2
  have hD (p : {p : ι × ι // p.1 ≠ p.2}) :
      ∃ x : V, D p x ≠ 0 := by
    by_contra hn
    push_neg at hn
    have he : f p.1.1 = f p.1.2 := by
      ext x
      exact sub_eq_zero.mp (by simpa only [D, LinearMap.sub_apply] using hn x)
    exact p.2 (hf he)
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists D hD
  refine ⟨x, ?_⟩
  intro i j hij
  by_contra hne
  exact hx ⟨(i, j), hne⟩ (by simpa only [D, LinearMap.sub_apply, sub_eq_zero] using hij)

end ClassicalFPP
