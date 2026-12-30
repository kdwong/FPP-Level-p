import SharedGK.Modules.Basic

noncomputable section
open scoped TensorProduct

set_option autoImplicit false
namespace ClassicalFPP.SectionThree

variable {W U E : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]

/-- The contribution of the inducing Lie action to the fibre equation. -/
def inducingDirection (d : W →ₗ[ℂ] Module.End ℂ E) (j : U →ₗ[ℂ] E) :
    W ⊗[ℂ] U →ₗ[ℂ] E :=
  (TensorProduct.lift d).comp (TensorProduct.map LinearMap.id j)

/-- The contribution of a scalar character to the fibre equation. -/
def scalarDirection (c : Module.Dual ℂ W) (j : U →ₗ[ℂ] E) :
    W ⊗[ℂ] U →ₗ[ℂ] E :=
  TensorProduct.lift (c.smulRight j)

theorem inducingDirection_tmul (d : W →ₗ[ℂ] Module.End ℂ E)
    (j : U →ₗ[ℂ] E) (w : W) (v : U) :
    inducingDirection d j (w ⊗ₜ[ℂ] v) = d w (j v) := by
  rw [inducingDirection, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LinearMap.id_apply]

theorem scalarDirection_tmul (c : Module.Dual ℂ W)
    (j : U →ₗ[ℂ] E) (w : W) (v : U) :
    scalarDirection c j (w ⊗ₜ[ℂ] v) = c w • j v := by
  rw [scalarDirection, TensorProduct.lift.tmul, LinearMap.smulRight_apply,
    LinearMap.smul_apply]

/-- Changing parabolic preserves the inducing term and the parameter
term and reverses the sign of the compact term including the half sum. -/
theorem projected_directions {V : Type*} [AddCommGroup V] [Module ℂ V]
    (C : Submodule ℂ V) (a b M H N φ : V →ₗ[ℂ] E) (u κ : ℂ)
    (ha : a = M + H + N) (hb : b = M - H + N)
    (hm : ∀ x ∈ C, M x = 0) (hh : ∀ x ∈ C, H x = κ • φ x)
    (hn : ∀ x ∈ C, N x = u • φ x) :
    (∀ x ∈ C, a x = (u + κ) • φ x) ∧
      (∀ x ∈ C, b x = (u - κ) • φ x) := by
  constructor
  · intro x hx
    rw [ha, LinearMap.add_apply, LinearMap.add_apply, hm x hx, hh x hx, hn x hx,
      zero_add, add_smul, add_comm]
  intro x hx
  rw [hb, LinearMap.add_apply, LinearMap.sub_apply, hm x hx, hh x hx, hn x hx,
    sub_smul]
  abel

end ClassicalFPP.SectionThree
