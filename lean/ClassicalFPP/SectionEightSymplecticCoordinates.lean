import ClassicalFPP.SectionEightSymplecticBlock
import ClassicalFPP.SphericalMomentsCoordinates

/-! The five linear coordinates of a primitive alternating tensor. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open SphericalMoments

/-- The traceless self-adjoint operator with scalar coordinate $t$
and off-diagonal block $B$. -/
def coordinates (t : ℂ) (B : Plane) : Block :=
  fromBlocks (t • (1 : Plane)) B (planeAdjoint B) ((-t) • (1 : Plane))

theorem coordinates_trace (t : ℂ) (B : Plane) : (coordinates t B).trace = 0 := by
  rw [coordinates,trace_blocks,trace_smul,trace_smul,neg_smul,add_neg_cancel]

theorem planeAdjoint_center (t : ℂ) : planeAdjoint (t • (1:Plane)) = t • (1:Plane) := by
  rw [planeAdjoint,transpose_smul,transpose_one,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,J_square,smul_neg,neg_neg]

theorem coordinates_mem (t : ℂ) (B : Plane) : coordinates t B ∈ traceless := by
  refine ⟨(adjoint_eq_self_iff _).mp ?_,coordinates_trace t B⟩
  rw [coordinates,adjoint_blocks,planeAdjoint_center,planeAdjoint_center,
    planeAdjoint_twice]

theorem coordinates_height (t : ℂ) (B : Plane) : height (coordinates t B) = t := by
  rw [height,coordinates,toBlocks_fromBlocks₁₁,trace_smul,trace_one,smul_eq_mul]
  exact mul_div_cancel_right₀ _ (by norm_num [Fintype.card_fin])

theorem coordinates_of_mem {X : Block} (h : X ∈ traceless) :
    coordinates (height X) X.toBlocks₁₂ = X := by
  obtain ⟨ha,ht⟩ := h
  have he := (adjoint_eq_self_iff X).mpr ha
  conv_lhs at he =>
    rw [← Matrix.fromBlocks_toBlocks X,adjoint_blocks]
  have h₁ : planeAdjoint X.toBlocks₁₁ = X.toBlocks₁₁ :=
    congrArg Matrix.toBlocks₁₁ he
  have h₂ : planeAdjoint X.toBlocks₂₂ = X.toBlocks₂₂ :=
    congrArg Matrix.toBlocks₂₂ he
  have h₃ : planeAdjoint X.toBlocks₁₂ = X.toBlocks₂₁ :=
    congrArg Matrix.toBlocks₂₁ he
  have h₄ : X.toBlocks₂₂.trace = -X.toBlocks₁₁.trace := by
    have hsum := trace_blocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
    rw [Matrix.fromBlocks_toBlocks,ht] at hsum
    exact eq_neg_of_add_eq_zero_right hsum.symm
  have h₅ : height X = X.toBlocks₁₁.trace / 2 := by simp [height]
  have h₆ : -(height X) = X.toBlocks₂₂.trace / 2 := by rw [h₅,h₄,neg_div]
  rw [coordinates,h₃,h₆,h₅,← planeAdjoint_scalar _ h₁,← planeAdjoint_scalar _ h₂,
    Matrix.fromBlocks_toBlocks]

/-- The square is the scalar $t^2+\det B$. -/
theorem coordinates_square (t : ℂ) (B : Plane) :
    coordinates t B * coordinates t B = (t^2+B.det) • (1:Block) := by
  rw [coordinates,fromBlocks_multiply,← Matrix.fromBlocks_one (l := Fin 2) (m := Fin 2),
    fromBlocks_smul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.one_mul,Matrix.mul_one,
    planeAdjoint_product,product_planeAdjoint,smul_smul,neg_mul_neg,neg_smul,
    add_neg_cancel,smul_zero,add_smul,sq]
  rw [add_comm (B.det • (1 : Plane))]

theorem square_of_trace {X : Block} (h : X ∈ traceless) (ht : (X*X).trace = 4) :
    X*X = 1 := by
  have he := coordinates_square (height X) X.toBlocks₁₂
  rw [coordinates_of_mem h] at he
  rw [he,trace_smul,trace_one,smul_eq_mul] at ht
  have hc : (Fintype.card Four : ℂ) = 4 := by norm_num [Four]
  rw [hc] at ht
  have hs : height X^2 + X.toBlocks₁₂.det = 1 :=
    mul_right_cancel₀ (by norm_num : (4:ℂ) ≠ 0) (by rw [one_mul]; exact ht)
  rw [he,hs,one_smul]

end ClassicalFPP.SectionEight.Active
