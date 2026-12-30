import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixMatrixWeights
import Mathlib.Tactic.LinearCombination

/-! The trace identity for a root vector and its opposite. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

theorem trace_commutator {n : Type} [Fintype n] (T X Y : Matrix n n ℂ) (a : ℂ)
    (h : ⁅T,X⁆ = a • X) : (T * ⁅X,Y⁆).trace = a * (X * Y).trace := by
  calc
    _ = (⁅T,X⁆ * Y).trace := by
      simp only [Ring.lie_def, mul_sub, sub_mul, trace_sub, ← Matrix.mul_assoc]
      rw [trace_mul_cycle T Y X]
    _ = _ := by rw [h, smul_mul_assoc, trace_smul, smul_eq_mul]

theorem trace_root_bracket {g ι : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
    (f : g →ₗ⁅ℂ⁆ Matrix ι ι ℂ) (T X Y H : g) (a : ℂ)
    (hv : ⁅T,X⁆ = a • X) (hy : ⁅X,Y⁆ = H) :
    (f T * f H).trace = a * (f X * f Y).trace := by
  rw [← hy,f.map_lie]
  exact trace_commutator _ _ _ _ (by rw [← f.map_lie, hv, map_smul])

theorem trace_coordinates {U ι : Type} [AddCommGroup U] [Module ℂ U] [Fintype ι]
    [DecidableEq ι] (b : U ≃ₗ[ℂ] (ι → ℂ)) (Y : U) (α : Module.Dual ℂ U)
    (c : ℂ) (hc : ∀ T, 2 * ∑ j, b T j * b Y j = α T * c) :
    ∃ d : ℂ, ∀ j, (Module.Basis.ofEquivFun b).dualBasis j Y =
      d * (Module.Basis.ofEquivFun b).dualBasis.repr α j := by
  refine ⟨c / 2,fun j ↦ ?_⟩
  let B := Module.Basis.ofEquivFun b
  have ht (i : ι) : b (B j) i = if j = i then 1 else 0 := by
    have h : B.repr (B j) i = if j = i then 1 else 0 := by
      rw [Module.Basis.repr_self, Finsupp.single_apply]
    simpa only [B, Module.Basis.ofEquivFun_repr_apply] using h
  have hh := hc (B j)
  simp only [ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hh
  rw [Module.Basis.dualBasis_apply,Module.Basis.ofEquivFun_repr_apply,Module.Basis.dualBasis_repr]
  change b Y j = c / 2 * α (B j)
  linear_combination hh / 2

end ClassicalFPP.SectionSeven
