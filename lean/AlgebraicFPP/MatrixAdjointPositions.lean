import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Trace

/-! Trace on a Lie algebra with a basis of matrix units. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I G : Type} [Fintype I] [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]

/-- The adjoint trace in a matrix Lie algebra spanned by a prescribed
set of matrix units is the sum of the corresponding roots. -/
theorem trace_ad_of_positions [DecidableEq I] (F : G →ₗ⁅ℂ⁆ Matrix I I ℂ)
    (hi : Function.Injective F) (s : I → I → Prop) [DecidableRel s]
    (hzero : ∀ X i j, ¬ s i j → F X i j = 0)
    (hu : ∀ i j, s i j → ∃ Y, F Y = Matrix.single i j 1)
    (X : G) : LinearMap.trace ℂ G (LieAlgebra.ad ℂ G X) =
      ∑ i, ∑ j, if s i j then F X i i - F X j j else 0 := by
  have he (i j : I) : ∃ Y, F Y = if s i j then Matrix.single i j 1 else 0 := by
    by_cases h : s i j
    · rw [if_pos h]
      exact hu i j h
    rw [if_neg h]
    exact ⟨0,map_zero F⟩
  choose E hE using he
  let c (i j : I) := (Matrix.entryLinearMap ℂ ℂ i j).comp F.toLinearMap
  have hex (Y : G) : Y = ∑ i, ∑ j, c i j Y • E i j := by
    apply hi
    simp only [map_sum,map_smul,hE]
    refine (Matrix.matrix_eq_sum_single (F Y)).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : s i j
    · rw [if_pos h,Matrix.smul_single,smul_eq_mul,mul_one] <;> rfl
    rw [if_neg h,smul_zero,hzero Y i j h,Matrix.single_zero]
  let a := LieAlgebra.ad ℂ G X
  have ha : a = ∑ i, ∑ j, (c i j).smulRight (a (E i j)) := by
    apply LinearMap.ext
    intro Y
    exact (congrArg a (hex Y)).trans (by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smulRight_apply])
  change LinearMap.trace ℂ G a = _
  rw [ha]
  simp only [map_sum,LinearMap.trace_smulRight]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change F ⁅X,E i j⁆ i j = _
  rw [F.map_lie,Ring.lie_def,hE]
  by_cases h : s i j
  · simp only [if_pos h,Matrix.sub_apply,Matrix.mul_single_apply_same,
      Matrix.single_mul_apply_same,mul_one,one_mul]
  simp only [if_neg h,mul_zero,zero_mul,sub_zero,Matrix.zero_apply]

end CompactMultiplicity

end ClassicalFPP
