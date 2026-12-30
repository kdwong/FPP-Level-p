import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.Killing

/-! A negative adjoint weight functional vanishes on a nonnegative
root subalgebra. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

/-- A functional of strictly negative adjoint weight annihilates the
parabolic defined by the nonnegative root evaluations. -/
theorem negative_adjoint_functional_vanishes_nonnegative
    (H : h) (L : g →ₗ[ℂ] ℂ) (a : ℝ) (ha : 0 < a)
    (hL : ∀ X, L ⁅H.val, X⁆ = -(a : ℂ) * L X) :
    (nonnegativeRootSubalgebra h H).toSubmodule ≤ LinearMap.ker L := by
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
  intro X hX
  change L X = 0
  have he := congrArg L (IsKilling.lie_eq_smul_of_mem_rootSpace hX H)
  change L ⁅H.val, X⁆ = L (α H • X) at he
  rw [hL, map_smul, smul_eq_mul] at he
  have hne : α H + (a : ℂ) ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  apply (mul_eq_zero.mp (show (α H + (a : ℂ)) * L X = 0 by linear_combination -he)).resolve_left hne

end ClassicalFPP
