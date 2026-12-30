import SharedGK.Modules.Basic
import ClassicalFPP.PositiveMinimum

/-! An upper bound for the eigenvalue of a nonnegative eigenform. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem second_weight {X : Module.End ℝ V} {B : LinearMap.BilinForm ℝ V}
    (hs : LinearMap.BilinForm.IsSymm B)
    (hi : ∀ x ∈ LinearMap.ker B, X x ∈ LinearMap.ker B)
    {x : V} {z : ℝ} (hx : X x - z • x ∈ LinearMap.ker B) (a : ℝ) :
    second X a B x x = 4 * (z^2 + a*z) * B x x := by
  have he : B (X x) = z • B x := by
    have h := LinearMap.mem_ker.mp hx
    rwa [map_sub,map_smul,sub_eq_zero] at h
  have hf : B (X (X x)) = z • B (X x) := by
    have h := LinearMap.mem_ker.mp (hi _ hx)
    rwa [map_sub X,map_smul X,map_sub B,map_smul B,sub_eq_zero] at h
  rw [second_apply,hs.eq x (X (X x)),hs.eq x (X x),hf,he]
  simp only [LinearMap.smul_apply,smul_eq_mul,hs.eq x (X x),he]
  ring

variable {ι : Type*} [Fintype ι] (A : ι → Module.End ℝ V)
  (p l : ι → ℝ)

/-- In every nonzero quotient by an invariant subspace it suffices to
have one joint eigenvector with the prescribed upper bound. -/
theorem eigenvalue_bound (hp : ∀ i, 0 < p i) {d : ℝ}
    (hwt : ∀ N : Submodule ℝ V, N ≠ ⊤ → (∀ i, ∀ x ∈ N, A i x ∈ N) →
      ∃ x, x ∉ N ∧ ∃ ν : ι → ℝ, value p l ν ≤ d ∧ ∀ i, A i x - ν i • x ∈ N)
    {B : LinearMap.BilinForm ℝ V} (hs : LinearMap.BilinForm.IsSymm B) (hb : ∀ v, 0 ≤ B v v)
    (hn : B ≠ 0) {s : ℝ} (he : diffusion A p l B = s • B) : s ≤ d := by
  have hi := invariant_ker A p l hp hs hb he
  obtain ⟨x,hx,ν,hν,hv⟩ := hwt (LinearMap.ker B)
    (fun h ↦ hn (LinearMap.ker_eq_top.mp h)) hi
  have heq : s = value p l ν := by
    apply mul_right_cancel₀ (show B x x ≠ 0 from fun h ↦ hx (null_ker hs hb h))
    have hh := diffusion_apply A p l B x x
    rw [he,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul] at hh
    rw [hh,value,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [second_weight hs (hi i) (hv i)]
    ring
  exact heq.le.trans hν

end ClassicalFPP.PositiveResolvent
