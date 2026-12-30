import ClassicalFPP.PositiveEigenform
import ClassicalFPP.PositiveTriangular
import ClassicalFPP.PositiveRankOne

/-! Extraction of the distinguished line from a positive definite form. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] (A : ι → Module.End ℝ V)
  (p l : ι → ℝ)

/-- A real subspace of symmetric forms containing a positive definite
form and stable under the indicated second order operator contains
the square of the distinguished linear functional. -/
theorem square_mem (hp : ∀ i, 0 < p i) {u : Module.Dual ℝ V} (hu : u ≠ 0)
    (μ : ι → ℝ) (hμ : ∀ i x, u (A i x) = μ i * u x)
    (hk : ∀ N : Submodule ℝ V, N ≠ ⊤ → (∀ i, ∀ x ∈ N, A i x ∈ N) → N ≤ LinearMap.ker u)
    (hwt : ∀ N : Submodule ℝ V, N ≠ ⊤ → (∀ i, ∀ x ∈ N, A i x ∈ N) →
      ∃ x, x ∉ N ∧ ∃ ν : ι → ℝ, value p l ν ≤ value p l μ ∧ ∀ i, A i x - ν i • x ∈ N)
    (S : Submodule ℝ (LinearMap.BilinForm ℝ V))
    (hs : ∀ B ∈ S, LinearMap.BilinForm.IsSymm B)
    (hi : ∀ B ∈ S, diffusion A p l B ∈ S)
    {W : LinearMap.BilinForm ℝ V} (hw : W ∈ S) (hw' : ∀ x, x ≠ 0 → 0 < W x x) :
    square u ∈ S := by
  obtain ⟨q,hq⟩ : ∃ q, u q ≠ 0 := by
    by_contra! h
    exact hu (LinearMap.ext h)
  have hq' : 0 < square u q q := by rw [square_apply]; exact mul_self_pos.mpr hq
  have he := square_eigen A p l u μ hμ
  obtain ⟨B,hB,hn,hb,a,ha,hA⟩ := exists_eigenform (diffusion A p l) S
    (fun _ h _ hx ↦ diffusion_minimum A p l hp h hx) hi hw hw' hq' he
  have heq := le_antisymm (eigenvalue_bound A p l hp hwt (hs B hB) hb hn hA) ha
  rw [heq] at hA
  obtain ⟨c,_,hc⟩ := rank_one A p l hp hu hk (hs B hB) hb hn hA he
  rw [hc]
  exact S.smul_mem _ hB

end ClassicalFPP.PositiveResolvent
