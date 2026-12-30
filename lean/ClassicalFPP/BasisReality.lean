import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Reality of basis coordinates under a semilinear conjugation. -/

noncomputable section

open Module
open scoped BigOperators ComplexConjugate

namespace ClassicalFPP

/-- If conjugation negates all basis vectors and a given vector, that
vector has real coordinates in the basis. -/
theorem basis_repr_im_eq_zero_of_conjugation
    {I V M : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    (b : Basis I ℂ V) (j : V →ₗ[ℂ] M) (hj : Function.Injective j)
    (σ : M →ₛₗ[starRingEnd ℂ] M)
    (hb : ∀ i, σ (j (b i)) = -j (b i))
    (x : V) (hx : σ (j x) = -j x) (i : I) :
    (b.repr x i).im = 0 := by
  classical
  let y := ∑ k : I, conj (b.repr x k) • b k
  have hjx : j x = ∑ k : I, b.repr x k • j (b k) := by
    simpa only [map_sum, map_smul] using (congrArg j (b.sum_repr x)).symm
  have hjy : j y = ∑ k : I, conj (b.repr x k) • j (b k) := by
    simp only [y, map_sum, map_smul]
  have hc : σ (j x) = -j y := by
    rw [hjx, map_sum, hjy, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smulₛₗ]
    change conj (b.repr x k) • σ (j (b k)) = _
    rw [hb, smul_neg]
  have hy : y = x := hj (neg_injective (hc.symm.trans hx))
  have hr : b.repr y i = conj (b.repr x i) := by
    simp [y, map_sum, map_smul, Finsupp.single_apply]
  have hz : conj (b.repr x i) = b.repr x i :=
    hr.symm.trans (congrArg (fun z ↦ b.repr z i) hy)
  have hi := congrArg Complex.im hz
  simp only [Complex.conj_im] at hi
  linarith

end ClassicalFPP
