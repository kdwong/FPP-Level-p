import ClassicalFPP.SphericalMomentsProjection
import Mathlib.Tactic.Ring

/-! The logarithmic derivative of the polar weight and the divergence of the compact projection. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
variable {T : Type*} [Fintype T] [DecidableEq T]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ

variable {ι : Type*} [Fintype ι]

/-- The coordinates of the compact tangent projection. -/
def lower (E : Mat) (Y : Big) : ℂ :=
  -2 * Matrix.trace (E * Y.toBlocks₂₁) / (Fintype.card T : ℂ)

/-- The prescribed rotation on a pair of adjacent blocks. -/
def generator (E F : Mat) : Big :=
  fromBlocks 0 ((2 : ℂ)⁻¹ • E) (-((2 : ℂ)⁻¹ • F)) 0

private theorem contraction (E : ι → Mat) (b : ι → ℂ) (Y : Big) :
    (∑ i, lower (E i) Y * (-b i)) =
      2 * Matrix.trace (Y.toBlocks₂₁ * ∑ i, b i • E i) / (Fintype.card T : ℂ) := by
  rw [Matrix.trace_mul_comm,Finset.sum_mul,Matrix.trace_sum,Finset.mul_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
  unfold lower
  ring

/-- The compact vector field acts on the polar weight by multiplication
by twice the difference of the two normalized diagonal traces. -/
theorem log_derivative (E : ι → Mat) (b : ι → ℂ) (Y : Big) {c : ℂ} {A B : Mat}
    (hp : polarProjection c A B * polarProjection c A B = polarProjection c A B)
    (hy : polarProjection c A B * (Y * polarProjection c A B) = Y * polarProjection c A B)
    (h : ∑ i, b i • E i = A+A) :
    (∑ i, lower (E i) Y * (-b i)) = (2*c) *
      (2 * (Matrix.trace (Y*polarProjection c A B) - Matrix.trace Y.toBlocks₂₂) /
        (Fintype.card T : ℂ)) := by
  rw [contraction,h,Matrix.mul_add,Matrix.trace_add,projection_trace Y hp hy]
  ring

private theorem generator_block (E F : Mat) (Y : Big) :
    (generator E F * Y - Y * generator E F).toBlocks₂₁ =
      -((2 : ℂ)⁻¹ • (F * Y.toBlocks₁₁)) + (2 : ℂ)⁻¹ • (Y.toBlocks₂₂ * F) := by
  have sub (P Q : Big) : (P-Q).toBlocks₂₁ = P.toBlocks₂₁-Q.toBlocks₂₁ := rfl
  rw [← Matrix.fromBlocks_toBlocks Y]
  simp only [generator,fromBlocks_multiply,sub,toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    zero_add,Matrix.neg_mul,Matrix.mul_neg,Matrix.smul_mul,Matrix.mul_smul,sub_neg_eq_add]

/-- Each compact direction contributes the same normalized difference
of the two diagonal traces to the divergence. -/
theorem lower_bracket (E F : Mat) (h : E*F=1) (h' : F*E=1) (Y : Big) :
    lower E (generator E F * Y - Y * generator E F) =
      (Matrix.trace Y.toBlocks₁₁ - Matrix.trace Y.toBlocks₂₂) / (Fintype.card T : ℂ) := by
  unfold lower
  rw [generator_block,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc E F,h,Matrix.one_mul,Matrix.trace_add,Matrix.trace_neg,
    Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_mul_cycle' E Y.toBlocks₂₂ F,
    ← Matrix.mul_assoc F E,h',Matrix.one_mul,smul_eq_mul,smul_eq_mul]
  ring

end ClassicalFPP.SphericalMoments
