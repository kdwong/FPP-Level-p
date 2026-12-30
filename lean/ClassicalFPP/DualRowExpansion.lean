import SharedGK.Modules.Basic

/-! Reconstruction from a distinguished vector and a finite family of dual vectors. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι]

theorem dual_row_expansion (U : Submodule ℂ V) (u : V) (v : ι → V)
    (f : Module.Dual ℂ V) (p : ι → Module.Dual ℂ V)
    (hu : u ∈ U) (hv : ∀ i, v i ∈ U) (hfu : f u = 1) (hfv : ∀ i, f (v i) = 0)
    (hpu : ∀ i, p i u = 0) (hpv : ∀ i j, p i (v j) = if i = j then 1 else 0)
    (hsep : ∀ X ∈ U, f X = 0 → (∀ i, p i X = 0) → X = 0)
    {X : V} (hX : X ∈ U) : X = f X • u + ∑ i, p i X • v i := by
  apply sub_eq_zero.mp
  apply hsep
  · exact U.sub_mem hX (U.add_mem (U.smul_mem _ hu)
      (U.sum_mem fun i _ ↦ U.smul_mem _ (hv i)))
  · simp [map_sum,hfu,hfv]
  intro i
  simp [map_sum,hpu,hpv,smul_eq_mul,mul_ite]

end ClassicalFPP
