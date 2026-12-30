import AlgebraicFPP.RealSubgroupExponential
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Continuity of the real exponential on each coordinate function. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct Nat
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2500

namespace ClassicalFPP.CompactFactor
open RationalComodule DerivationSeries
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]

/-- On each bounded interval the absolute series at its radius is
a summable majorant for the exponential series of a regular function. -/
theorem exponentialPoint_continuous (Z : AlgebraicGroupLieAlgebra ℝ A) (a : A) :
    Continuous fun t ↦ (exponentialPoint Z t).ofConv a := by
  let p := Bialgebra.counitAlgHom ℝ A
  let f (n : ℕ) (t : ℝ) := term Z.val p t a n
  change Continuous (fun t ↦ ∑' n, f n t)
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := |x| + 1
  have hx : |x| < R := lt_add_one _
  have hR := (abs_nonneg x).trans hx.le
  have hd := (exponential Z.val p (invariant_locally_finite Z) a).1 R
  have hs : ContinuousOn (fun t ↦ ∑' n, f n t) (Set.Ioo (-R) R) := by
    refine continuousOn_tsum (f := f) (fun n ↦ ?_) hd.abs ?_
    · dsimp only [f,term]
      fun_prop
    intro n y hy
    have hy' : |y| ≤ R := (abs_lt.mpr hy).le
    dsimp only [f,term]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_div,abs_pow,abs_pow,abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy' _) (abs_nonneg _))
      (abs_nonneg _)
  exact hs.continuousAt (isOpen_Ioo.mem_nhds (abs_lt.mp hx))

end ClassicalFPP.CompactFactor
