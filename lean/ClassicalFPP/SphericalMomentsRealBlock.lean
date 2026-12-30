import ClassicalFPP.SphericalMomentsSelfAdjointBlock

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
local notation "Mat" => Matrix (Fin 1) (Fin 1) ℂ
local notation "Big" => Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ

theorem scalar_one (A : Mat) : A = A 0 0 • (1 : Mat) := by
  ext i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  simp

/-- The trace basis for a real off-diagonal block consists just of the unit. -/
theorem real_lower (A : Mat) :
    ∑ _ : Fin 1, (Matrix.trace ((1 : Mat) * A) / (Fintype.card (Fin 1) : ℂ)) •
      (1 : Mat) = A := by
  simp [Matrix.trace_fin_one,← scalar_one A]

theorem real_upper (A : Mat) :
    ∑ _ : Fin 1, (Matrix.trace (A * (1 : Mat)) / (Fintype.card (Fin 1) : ℂ)) •
      (1 : Mat) = A := by
  simp [Matrix.trace_fin_one,← scalar_one A]

/-- On the real two-plane the traceless symmetric orbit is a circle. -/
theorem real_block (X : Big) (h : X.toBlocks₂₁ = X.toBlocks₁₂)
    (ht : Matrix.trace X = 0)
    (hs : Matrix.trace (X*X) = Matrix.trace (1 : Big)) :
    X.toBlocks₁₁ = height X • (1 : Mat) ∧ X.toBlocks₂₂ = -height X • (1 : Mat) ∧
      X*X=1 ∧ Matrix.trace (X.toBlocks₁₂ * (1 : Mat)) =
        Matrix.trace ((1 : Mat) * X.toBlocks₂₁) := by
  obtain ⟨hu,hl⟩ := scalar_blocks X ⟨_,_,scalar_one _,scalar_one _⟩ ht
  refine ⟨hu,hl,square_of_trace X hu hl ?_ hs,by rw [h,Matrix.one_mul,Matrix.mul_one]⟩
  rw [h]
  exact ⟨_,scalar_one _,scalar_one _⟩

end ClassicalFPP.SphericalMoments
