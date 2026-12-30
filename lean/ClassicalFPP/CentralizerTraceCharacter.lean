import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The trace character on a matrix representation commuting with a fixed projection. -/

noncomputable section
open Matrix LieAlgebra
set_option autoImplicit false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

variable {l J : Type*} [LieRing l] [LieAlgebra ℂ l] [Fintype J] [DecidableEq J]

/-- A matrix representation preserving the decomposition defined by a
projection has its weighted defining trace as a Lie algebra character. -/
def centralizerTraceCharacter (F : l →ₗ⁅ℂ⁆ Matrix J J ℂ) (P : Matrix J J ℂ)
    (hP : ∀ X, P * F X = F X * P) : l →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := (Matrix.traceLinearMap J ℂ ℂ).comp
    ((LinearMap.mulLeft ℂ P).comp F.toLinearMap)
  map_lie' := by
    intro X Y
    change Matrix.trace (P * F ⁅X, Y⁆) = ⁅_, _⁆
    rw [F.map_lie]
    change Matrix.trace (P * (F X * F Y - F Y * F X)) =
      ⁅Matrix.trace (P * F X), Matrix.trace (P * F Y)⁆
    rw [show ⁅Matrix.trace (P * F X), Matrix.trace (P * F Y)⁆ = (0 : ℂ) by
      simp only [Ring.lie_def, mul_comm (Matrix.trace (P * F X)), sub_self]]
    change Matrix.trace (P * (F X * F Y - F Y * F X)) = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
    calc
      Matrix.trace (P * (F X * F Y)) = Matrix.trace ((F X * P) * F Y) := by
        rw [← Matrix.mul_assoc, hP]
      _ = Matrix.trace (P * (F Y * F X)) := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm (F X), Matrix.mul_assoc]

/-- Every complex-valued Lie algebra character vanishes on the derived
algebra. -/
theorem lieCharacter_zero_on_derived (χ : l →ₗ⁅ℂ⁆ ℂ) (Y : l)
    (hY : Y ∈ LieAlgebra.derivedSeries ℂ l 1) : χ Y = 0 := by
  have hspan : Y ∈ Submodule.span ℂ {v : l | ∃ a b : l, ⁅a, b⁆ = v} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]
    exact hY
  have hker : Submodule.span ℂ {v : l | ∃ a b : l, ⁅a, b⁆ = v} ≤ χ.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    change χ ⁅a, b⁆ = 0
    rw [χ.map_lie, Ring.lie_def, mul_comm, sub_self]
  exact hker hspan

end ClassicalFPP
