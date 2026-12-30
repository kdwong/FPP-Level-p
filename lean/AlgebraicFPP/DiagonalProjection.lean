import AlgebraicFPP.DiagonalLeviEntries

/-! The Levi projection is the block diagonal truncation of the original matrix. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace MatrixResolution
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I g : Type} [Fintype I] [DecidableEq I] [LieRing g] [LieAlgebra ℂ g]
variable {L : g →ₗ⁅ℂ⁆ Matrix I I ℂ} (hi : Function.Injective L)
  {H : g} {r : I → ℝ} (hh : L H = diagonal fun i ↦ (r i : ℂ))
include hi hh

variable [FiniteDimensional ℂ g]

theorem projection_entries (hA : (⨆ z : ℂ, (ad ℂ g H).eigenspace z) = ⊤)
    (hreal : ∀ z : ℂ, ∀ x : g, x ≠ 0 → ⁅H,x⁆ = z • x → z.im = 0)
    (X : nonnegativeAdjointSubalgebra H) (i j : I) :
    L (adjointGradingLeviProjection H hA hreal X).val i j =
      if r i = r j then L X.val i j else 0 := by
  let π := adjointGradingLeviProjection H hA hreal
  let Y := π X
  by_cases h : r i = r j
  · rw [if_pos h]
    let V : nonnegativeAdjointSubalgebra H :=
      ⟨Y.val,adjointCentralizer_le_nonnegative H Y.property⟩
    have hu : (X - V).val ∈ adjointGradingRadical H := by
      apply (adjointGradingLeviProjection_kernel H hA hreal _).mp
      have hp : π V = Y := adjointGradingLeviProjection_left H hA hreal Y
      exact (map_sub π X V).trans (sub_eq_zero.mpr hp.symm)
    have e := (radical_entries hi hh _).mp hu i j (by rw [h]; exact lt_irrefl _)
    change L (X.val - Y.val) i j = 0 at e
    rw [map_sub,Matrix.sub_apply,sub_eq_zero] at e
    exact e.symm
  rw [if_neg h]
  exact (centralizer_entries hi hh _).mp Y.property i j h

end MatrixResolution

end ClassicalFPP
