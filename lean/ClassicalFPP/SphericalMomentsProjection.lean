import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-! Traces on a two-block projection, for the compact rank-one calculation. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
variable {T : Type*} [Fintype T] [DecidableEq T]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ

/-- The projection onto the transported first summand. -/
def polarProjection (c : ℂ) (A B : Mat) : Big :=
  fromBlocks ((1-c) • (1 : Mat)) A B (c • (1 : Mat))

theorem projection_product {c : ℂ} {A B : Mat}
    (hp : polarProjection c A B * polarProjection c A B = polarProjection c A B) :
    A * B = (c*(1-c)) • (1 : Mat) := by
  have e := congrArg Matrix.toBlocks₁₁ hp
  simp only [polarProjection,fromBlocks_multiply,toBlocks_fromBlocks₁₁,
    smul_mul_assoc,one_mul,smul_smul] at e
  rw [eq_sub_of_add_eq' e,← sub_smul]
  congr 1
  ring

theorem trace_blocks (A B C D : Mat) :
    Matrix.trace (fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,
    fromBlocks_apply₁₁,fromBlocks_apply₂₂]

private theorem lower_trace {c : ℂ} {A B : Mat} (U V W Z : Mat)
    (hp : polarProjection c A B * polarProjection c A B = polarProjection c A B)
    (h : B * (U * A + c • V) + c • (W * A + c • Z) = W * A + c • Z) :
    Matrix.trace (W * A) =
      c * (Matrix.trace ((1-c) • U + V * B) +
        Matrix.trace (W * A + c • Z) - Matrix.trace Z) := by
  have e := congrArg Matrix.trace h
  rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc B U,Matrix.trace_add,
    Matrix.trace_add,Matrix.trace_mul_cycle B U A,projection_product hp,
    smul_mul_assoc,one_mul] at e
  simp only [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at e ⊢
  rw [Matrix.trace_mul_comm B V] at e
  linear_combination -e

/-- For an operator preserving the image of a projection with scalar
diagonal blocks, the lower off-diagonal trace is divisible by the
lower scalar of the projection. The identity holds also at zero. -/
theorem projection_trace {c : ℂ} {A B : Mat} (Y : Big)
    (hp : polarProjection c A B * polarProjection c A B = polarProjection c A B)
    (hy : polarProjection c A B * (Y * polarProjection c A B) = Y * polarProjection c A B) :
    Matrix.trace (Y.toBlocks₂₁ * A) =
      c * (Matrix.trace (Y * polarProjection c A B) - Matrix.trace Y.toBlocks₂₂) := by
  have e := congrArg Matrix.toBlocks₂₂ hy
  rw [← Matrix.fromBlocks_toBlocks Y] at e ⊢
  simp only [polarProjection,fromBlocks_multiply,toBlocks_fromBlocks₂₂,
    toBlocks_fromBlocks₂₁,Matrix.mul_smul,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul,
    trace_blocks] at e ⊢
  exact lower_trace _ _ _ _ hp e

end ClassicalFPP.SphericalMoments
