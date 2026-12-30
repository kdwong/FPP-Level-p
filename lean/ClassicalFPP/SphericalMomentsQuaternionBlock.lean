import ClassicalFPP.SphericalMomentsSelfAdjointBlock
import ClassicalFPP.SphericalMomentsQuaternionBasis

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Big" => Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

private theorem scalar_of_adjugate (A : Mat) (h : A.adjugate = A) :
    A = A 0 0 • (1 : Mat) := by
  rw [Matrix.adjugate_fin_two] at h
  have he (i j : Fin 2) := congrArg (fun X : Mat ↦ X i j) h
  have h₁ := he 0 1
  have h₂ := he 1 0
  have h₃ := he 1 1
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h₁ h₂ h₃
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp; linear_combination -h₁ / 2
  · simp; linear_combination -h₂ / 2
  · simpa using h₃.symm

/-- On a pair of quaternionic lines the symplectic transpose on each
complex plane is the adjugate. The traceless self-adjoint orbit has
four transverse coordinates and a single height. -/
theorem quaternionic_block (X : Big)
    (ha : X.toBlocks₁₁.adjugate = X.toBlocks₁₁)
    (hb : X.toBlocks₂₂.adjugate = X.toBlocks₂₂)
    (hc : X.toBlocks₁₂.adjugate = X.toBlocks₂₁)
    (ht : Matrix.trace X = 0)
    (hs : Matrix.trace (X*X) = Matrix.trace (1 : Big)) :
    X.toBlocks₁₁ = height X • (1 : Mat) ∧ X.toBlocks₂₂ = -height X • (1 : Mat) ∧
      X*X=1 ∧ ∀ E : Mat, Matrix.trace (X.toBlocks₁₂ * E.adjugate) =
        Matrix.trace (E * X.toBlocks₂₁) := by
  obtain ⟨hu,hl⟩ := scalar_blocks X
    ⟨_,_,scalar_of_adjugate _ ha,scalar_of_adjugate _ hb⟩ ht
  refine ⟨hu,hl,square_of_trace X hu hl ?_ hs,?_⟩
  · rw [← hc]
    exact ⟨_,Matrix.mul_adjugate _,Matrix.adjugate_mul _⟩
  · intro E
    rw [← hc]
    exact trace_adjugate_two _ E

end ClassicalFPP.SphericalMoments
