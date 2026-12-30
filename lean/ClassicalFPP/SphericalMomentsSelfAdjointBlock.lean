import ClassicalFPP.SphericalMomentsCoordinates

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

/-- The two scalar blocks of a traceless self-adjoint matrix are
opposites. The first scalar is its normalized upper trace. -/
theorem scalar_blocks (X : Big)
    (h : ∃ a b : ℂ, X.toBlocks₁₁ = a • (1 : Mat) ∧ X.toBlocks₂₂ = b • (1 : Mat))
    (ht : Matrix.trace X = 0) :
    X.toBlocks₁₁ = height X • (1 : Mat) ∧ X.toBlocks₂₂ = -height X • (1 : Mat) := by
  obtain ⟨a,b,ha,hb⟩ := h
  have hn : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : height X = a := by
    rw [height,ha,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,mul_div_cancel_right₀ _ hn]
  rw [← Matrix.fromBlocks_toBlocks X,trace_blocks,ha,hb,Matrix.trace_smul,Matrix.trace_smul,
    smul_eq_mul,smul_eq_mul,Matrix.trace_one,← add_mul] at ht
  have e := (mul_eq_zero.mp ht).resolve_right hn
  rw [hh,ha,hb,show b = -a from eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)]
  exact ⟨rfl,rfl⟩

private theorem square_blocks (a b : ℂ) (U V : Mat)
    (h : U*V=b • (1 : Mat)) (h' : V*U=b • (1 : Mat)) :
    let X := Matrix.fromBlocks (a • (1 : Mat)) U V (-a • (1 : Mat))
    X * X = (a*a+b) • (1 : Big) := by
  dsimp only
  rw [Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one (l := T) (m := T),
    Matrix.fromBlocks_smul,h,h']
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,
    Matrix.neg_mul,Matrix.mul_neg,neg_mul_neg,neg_neg,neg_smul,add_neg_cancel,neg_add_cancel,smul_zero,add_smul,add_comm]

/-- On the traceless subspace the square is scalar. Its trace fixes
the scalar on the orbit of the grading element. -/
theorem square_of_trace (X : Big)
    (hu : X.toBlocks₁₁ = height X • (1 : Mat))
    (hl : X.toBlocks₂₂ = -height X • (1 : Mat))
    (hm : ∃ b : ℂ, X.toBlocks₁₂ * X.toBlocks₂₁ = b • (1 : Mat) ∧
      X.toBlocks₂₁ * X.toBlocks₁₂ = b • (1 : Mat))
    (ht : Matrix.trace (X*X) = Matrix.trace (1 : Big)) : X * X = 1 := by
  obtain ⟨b,h,h'⟩ := hm
  have he : X * X = (height X * height X + b) • (1 : Big) := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks X,hu,hl]
    exact square_blocks (height X) b _ _ h h'
  have hn : Matrix.trace (1 : Big) ≠ 0 := by
    rw [Matrix.trace_one]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [he,Matrix.trace_smul,smul_eq_mul] at ht
  rw [he,show height X * height X + b = 1 from mul_right_cancel₀ hn (ht.trans (one_mul _).symm),
    one_smul]

end ClassicalFPP.SphericalMoments
