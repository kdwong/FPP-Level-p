import AlgebraicFPP.Symplectic.FockAdjoint

noncomputable section
open Module
open scoped ComplexConjugate BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ClassicalFPP.Oscillator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
local notation "L" => I ⊕ I
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "G" => LieAlgebra.Symplectic.sp I ℂ
local notation "P" => MvPolynomial (I × D) ℂ
local notation "E" => Module.End ℂ (MvPolynomial (I × D) ℂ)

local notation "N" => Matrix I I ℂ

/-- The negative transpose after the Cayley transform is the native phase
of the matrix coordinates in Section 4. -/
theorem native_real (X : G) (Y R S : M) (hY : ∀ i j, conj (Y i j) = Y i j)
    (hR : R = Matrix.fromBlocks ((1/2 : ℂ) • (1 : N))
      ((Complex.I / 2) • (1 : N)) (Complex.I • (1 : N)) 1)
    (hS : S = Matrix.fromBlocks 1 ((-Complex.I / 2) • (1 : N))
      (-Complex.I • (1 : N)) ((1/2 : ℂ) • (1 : N)))
    (hX : X.val = -(R * Y * S)ᵀ) : IsReal X := by
  intro i j
  rw [pairing_symm X (Sum.swap j), pairing, hX, neg_neg, hR, hS,
    ← Matrix.fromBlocks_toBlocks Y, Matrix.J]
  simp only [Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.fromBlocks_transpose, Matrix.mul_zero,
    Matrix.mul_neg, zero_add, add_zero]
  cases i <;> cases j <;>
    simp only [Sum.swap_inl, Sum.swap_inr, scale, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Matrix.of_apply, map_mul, map_add, map_neg, map_div₀, map_one, map_ofNat,
      Complex.conj_I, hY] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

end ClassicalFPP.Oscillator
