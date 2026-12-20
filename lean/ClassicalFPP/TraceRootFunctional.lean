import ClassicalFPP.NonnegativeRootFunctional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Lie.OfAssociative

/-! Positive root vectors give negative adjoint weight functionals by
the invariant trace pairing. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type*} [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]

/-- The trace pairing with a specified element in a matrix representation. -/
def traceRootFunctional (f : g →ₗ⁅ℂ⁆ Matrix I I ℂ) (E : g) : g →ₗ[ℂ] ℂ where
  toFun X := Matrix.trace (f E * f X)
  map_add' X Y := by rw [map_add, Matrix.mul_add, Matrix.trace_add]
  map_smul' z X := by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul]; rfl

theorem traceRootFunctional_adjoint
    (f : g →ₗ⁅ℂ⁆ Matrix I I ℂ) (H E : g) (a : ℂ) (hE : ⁅H, E⁆ = a • E)
    (X : g) : traceRootFunctional f E ⁅H, X⁆ = -a * traceRootFunctional f E X := by
  have he : f H * f E - f E * f H = a • f E := by
    have h := congrArg f hE
    rw [f.map_lie, map_smul] at h
    exact h
  have hn : f E * f H - f H * f E = (-a) • f E := by
    calc
      _ = -(f H * f E - f E * f H) := by noncomm_ring
      _ = (-a) • f E := by rw [he]; simp
  change Matrix.trace (f E * f ⁅H, X⁆) = -a * Matrix.trace (f E * f X)
  rw [f.map_lie]
  change Matrix.trace (f E * (f H * f X - f X * f H)) = _
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle (f E) (f X) (f H), ← Matrix.trace_sub, ← Matrix.sub_mul,
    hn, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem traceRootFunctional_vanishes_nonnegative
    [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H : h) (f : g →ₗ⁅ℂ⁆ Matrix I I ℂ) (E : g) (a : ℝ) (ha : 0 < a)
    (hE : ⁅H.val, E⁆ = (a : ℂ) • E) :
    (nonnegativeRootSubalgebra h H).toSubmodule ≤ LinearMap.ker (traceRootFunctional f E) :=
  negative_adjoint_functional_vanishes_nonnegative h H (traceRootFunctional f E) a ha
    (traceRootFunctional_adjoint f H.val E (a : ℂ) hE)

end ClassicalFPP
