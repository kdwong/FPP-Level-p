import ClassicalFPP.TypeABlockDeterminant
import ClassicalFPP.RealMatrixContragredient

/-! Removal of the common central exponent in a real block exchange. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace ClassicalFPP.MatrixNormalization

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))

/-- On the real two-block parabolic, the parameter with block exponents
`x` and `y` is the product of the common determinant character with
exponent `(x+y)/2` and the parameter of difference `x-y`. -/
theorem realBlockExchange_exponent_decomposition (e : J ≃ A ⊕ D) (g : P[e]) (x y : ℂ) :
    Complex.exp (x * ((blockLog e g).toAdd.1 : ℂ) + y * ((blockLog e g).toAdd.2 : ℂ)) =
      Complex.exp (((x + y) / 2) * ((logAbsDet g.val).toAdd : ℂ)) *
      Complex.exp (((x - y) / 2) * (((blockLog e g).toAdd.1 : ℂ) -
        ((blockLog e g).toAdd.2 : ℂ))) := by
  rw [← Complex.exp_add, logAbsDet_eq_sum_blockLog e g, Complex.ofReal_add]
  congr 1
  ring

/-- When the exponents are equal, the whole continuous parameter is the
restriction of one character of the ambient general linear group. -/
theorem realBlockExchange_exponent_equal (e : J ≃ A ⊕ D) (g : P[e]) (x : ℂ) :
    Complex.exp (x * ((blockLog e g).toAdd.1 : ℂ) + x * ((blockLog e g).toAdd.2 : ℂ)) =
      Complex.exp (x * ((logAbsDet g.val).toAdd : ℂ)) := by
  rw [← mul_add, ← Complex.ofReal_add, logAbsDet_eq_sum_blockLog e g]

/-- The logarithmic determinant changes sign when the positive and
negative halves of a symplectic split block are exchanged. -/
theorem logAbsDet_generalLinearInverseTranspose {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (logAbsDet (generalLinearInverseTranspose g)).toAdd = -(logAbsDet g).toAdd := by
  change Real.log (g⁻¹.val.transpose.det) = -(logAbsDet g).toAdd
  rw [Matrix.det_transpose]
  exact congrArg Multiplicative.toAdd (map_inv logAbsDet g)

/-- The quarter turn in the real symplectic block replaces the
indicated general linear matrix by its inverse transpose. -/
theorem symplecticQuarterTurn_on_splitBlock {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    Matrix.J (Fin n) ℝ * (Matrix.fromBlocks g.val 0 0 g⁻¹.val.transpose) =
      Matrix.fromBlocks (generalLinearInverseTranspose g).val 0 0
        (generalLinearInverseTranspose g)⁻¹.val.transpose * Matrix.J (Fin n) ℝ := by
  change Matrix.fromBlocks 0 (-1) 1 0 * Matrix.fromBlocks g.val 0 0 g⁻¹.val.transpose =
    Matrix.fromBlocks g⁻¹.val.transpose 0 0 (g.val.transpose.transpose) * Matrix.fromBlocks 0 (-1) 1 0
  simp [Matrix.fromBlocks_multiply]
end ClassicalFPP.MatrixNormalization
