import ClassicalFPP.SphericalMomentsLowerTrace

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
variable {T : Type*} [Fintype T] [DecidableEq T]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ

variable [Nonempty T]

/-- The normalized trace of the upper diagonal block. -/
def height (X : Big) : ℂ :=
  Matrix.trace X.toBlocks₁₁ / (Fintype.card T : ℂ)

/-- An off-diagonal coordinate paired with the matrix `E`. -/
def transverse (E : Mat) (X : Big) : ℂ :=
  Matrix.trace (E * X.toBlocks₂₁) / (Fintype.card T : ℂ)

theorem transverse_bracket (E F : Mat) (h : E*F=1) (h' : F*E=1) (Y : Big)
    (ht : Matrix.trace Y.toBlocks₂₂ = -Matrix.trace Y.toBlocks₁₁) :
    transverse E (generator E F * Y - Y * generator E F) = -height Y := by
  have he := lower_bracket E F h h' Y
  unfold lower at he
  rw [ht] at he
  unfold height transverse
  linear_combination -he / 2

private theorem generator_upper (E F : Mat) (Y : Big) :
    (generator E F * Y - Y * generator E F).toBlocks₁₁ =
      (2 : ℂ)⁻¹ • (E * Y.toBlocks₂₁) + (2 : ℂ)⁻¹ • (Y.toBlocks₁₂ * F) := by
  have sub (P Q : Big) : (P-Q).toBlocks₁₁ = P.toBlocks₁₁-Q.toBlocks₁₁ := rfl
  rw [← Matrix.fromBlocks_toBlocks Y]
  simp only [generator,fromBlocks_multiply,sub,toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,Matrix.mul_neg,Matrix.smul_mul,Matrix.mul_smul,sub_neg_eq_add]

theorem height_bracket (E F : Mat) (Y : Big)
    (h : Matrix.trace (Y.toBlocks₁₂ * F) = Matrix.trace (E * Y.toBlocks₂₁)) :
    height (generator E F * Y - Y * generator E F) = transverse E Y := by
  unfold height transverse
  rw [generator_upper,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,h,
    smul_eq_mul]
  ring

/-- The trace pairing recovers the equation of the compact sphere. -/
theorem transverse_norm {ι : Type*} [Fintype ι] (E : ι → Mat) (X : Big)
    (hb : ∑ i, transverse (E i) X • E i = X.toBlocks₁₂)
    (hh : X.toBlocks₁₁ = height X • (1 : Mat)) (hx : X * X = 1) :
    ∑ i, transverse (E i) X * transverse (E i) X = (1-height X) * (2-(1-height X)) := by
  have h : X.toBlocks₁₁ * X.toBlocks₁₁ + X.toBlocks₁₂ * X.toBlocks₂₁ = (1 : Mat) := by
    have h := congrArg Matrix.toBlocks₁₁ hx
    rw [← Matrix.fromBlocks_one (l := T) (m := T)] at h
    conv_lhs at h =>
      rw [← Matrix.fromBlocks_toBlocks X,fromBlocks_multiply,toBlocks_fromBlocks₁₁]
    exact h
  rw [hh,smul_mul_assoc,Matrix.one_mul,smul_smul,← hb] at h
  have he := congrArg Matrix.trace h
  rw [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,
    Finset.sum_mul,Matrix.trace_sum] at he
  have hn : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := T)
  apply mul_left_cancel₀ hn
  rw [Finset.mul_sum]
  have e (i : ι) : (Fintype.card T : ℂ) * (transverse (E i) X * transverse (E i) X) =
      Matrix.trace ((transverse (E i) X • E i) * X.toBlocks₂₁) := by
    rw [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
    unfold transverse
    field_simp
  rw [Finset.sum_congr rfl (fun i _ ↦ e i)]
  linear_combination he

end ClassicalFPP.SphericalMoments
