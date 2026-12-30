import ClassicalFPP.SphericalActiveAdjointDecomposition
import ClassicalFPP.SymmetricSupportTrace
import ClassicalFPP.MatrixTracePairing

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable {k : Type} [LieRing k] [LieAlgebra ℂ k] (j : k →ₗ⁅ℂ⁆ l)
variable (ρ : Matrix T T ℂ →ₗ[ℂ] Matrix T T ℂ)

/-- Orthogonality of the compact and self-adjoint summands for the trace form. -/
theorem symmetricSpace_orthogonal (hK : ∀ Z, Z ∈ j.range ↔ Skew ρ (L Z))
    (hm : ∀ a b, ρ (a*b) = ρ b * ρ a)
    (ht : ∀ a, Matrix.trace (ρ a) = Matrix.trace a)
    (X : l) (hX : X ∈ symmetricSpace L ρ) (A : k) :
    matrixTracePairing L X (j A) = 0 := by
  apply complex_eq_zero_of_eq_neg
  have hx := (symmetricSpace_iff L ρ X).mp hX
  calc
    _ = Matrix.trace (blockAdjoint ρ (L X * L (j A))) :=
      (adjoint_trace ρ ht _).symm
    _ = -matrixTracePairing L X (j A) := by
      rw [adjoint_product ρ hm,hx,compact_adjoint_neg L j ρ hK,neg_mul,Matrix.trace_neg,
        Matrix.trace_mul_comm,matrixTracePairing_apply]

end ClassicalFPP.SectionNine.CompactInduction
