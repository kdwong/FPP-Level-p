import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.NoncommRing

/-! The sign conjugation on a paired symplectic coordinate space. -/

noncomputable section
open Matrix

set_option autoImplicit false

namespace ClassicalFPP

variable (I R : Type*) [Fintype I] [DecidableEq I] [CommRing R]

/-- The involution which is one on the first coordinate half and minus
one on the second coordinate half. -/
def symplecticSignMatrix : Matrix (I ⊕ I) (I ⊕ I) R := Matrix.fromBlocks 1 0 0 (-1)

local notation "D" => symplecticSignMatrix I R

theorem symplecticSignMatrix_square : D * D = 1 := by
  simp [symplecticSignMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem symplecticSignMatrix_transpose : (D).transpose = D := by
  simp [symplecticSignMatrix, Matrix.fromBlocks_transpose]

theorem symplecticSignMatrix_form : D * Matrix.J I R * D = -Matrix.J I R := by
  simp [symplecticSignMatrix, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

private theorem signConjugate_mem (A : Matrix.symplecticGroup I R) :
    D * A.val * D ∈ Matrix.symplecticGroup I R := by
  apply SymplecticGroup.mem_iff.mpr
  calc
    (D * A.val * D) * Matrix.J I R * (D * A.val * D).transpose =
        D * (A.val * (D * Matrix.J I R * D) * A.val.transpose) * D := by
      simp only [Matrix.transpose_mul, symplecticSignMatrix_transpose, Matrix.mul_assoc]
    _ = D * (A.val * (-Matrix.J I R) * A.val.transpose) * D := by
      rw [symplecticSignMatrix_form]
    _ = -(D * (A.val * Matrix.J I R * A.val.transpose) * D) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul]
    _ = -(D * Matrix.J I R * D) := by rw [SymplecticGroup.mem_iff.mp A.property]
    _ = Matrix.J I R := by rw [symplecticSignMatrix_form, neg_neg]

private theorem signConjugate_twice (A : Matrix (I ⊕ I) (I ⊕ I) R) :
    D * (D * A * D) * D = A := by
  calc
    _ = (D * D) * A * (D * D) := by noncomm_ring
    _ = A := by rw [symplecticSignMatrix_square, one_mul, mul_one]

/-- Conjugation by the sign matrix preserves the full symplectic group.
Over the complex field it is the conjugation induced by the diagonal
quarter-turn on the two coordinate halves. -/
def symplecticSignConjugation : Matrix.symplecticGroup I R ≃* Matrix.symplecticGroup I R where
  toFun A := ⟨D * A.val * D, signConjugate_mem I R A⟩
  invFun A := ⟨D * A.val * D, signConjugate_mem I R A⟩
  left_inv A := Subtype.ext (signConjugate_twice I R A.val)
  right_inv A := Subtype.ext (signConjugate_twice I R A.val)
  map_mul' A B := by
    apply Subtype.ext
    change D * (A.val * B.val) * D = (D * A.val * D) * (D * B.val * D)
    symm
    calc
      _ = D * (A.val * (D * D) * B.val) * D := by noncomm_ring
      _ = D * (A.val * B.val) * D := by rw [symplecticSignMatrix_square, mul_one]

@[simp] theorem symplecticSignConjugation_val (A : Matrix.symplecticGroup I R) :
    (symplecticSignConjugation I R A).val = D * A.val * D := rfl

theorem symplecticSignConjugation_blocks (A : Matrix.symplecticGroup I R) :
    (symplecticSignConjugation I R A).val =
      Matrix.fromBlocks A.val.toBlocks₁₁ (-A.val.toBlocks₁₂)
        (-A.val.toBlocks₂₁) A.val.toBlocks₂₂ := by
  rw [symplecticSignConjugation_val]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A.val]
  simp [symplecticSignMatrix, Matrix.fromBlocks_multiply]

end ClassicalFPP
