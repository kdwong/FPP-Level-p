import ClassicalFPP.SymplecticSignConjugation
import Mathlib.Data.Complex.Basic

/-! The prescribed sign conjugation is inner over the complex field. -/

noncomputable section
open Matrix

namespace ClassicalFPP

variable (I : Type*) [Fintype I] [DecidableEq I]

/-- The symplectic diagonal element with eigenvalues i and -i on the
two prescribed coordinate halves. -/
def symplecticSignConjugatingElement : Matrix.symplecticGroup I ℂ :=
  ⟨Complex.I • symplecticSignMatrix I ℂ, by
    apply SymplecticGroup.mem_iff.mpr
    simp only [Matrix.transpose_smul, symplecticSignMatrix_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
      symplecticSignMatrix_form, neg_one_smul, neg_neg]⟩

/-- Multiplication by this fixed original symplectic element transforms
the prescribed sign-conjugate action into the original action. -/
theorem symplecticSignConjugatingElement_mul (g : Matrix.symplecticGroup I ℂ) :
    symplecticSignConjugatingElement I * symplecticSignConjugation I ℂ g =
      g * symplecticSignConjugatingElement I := by
  apply Subtype.ext
  change (Complex.I • symplecticSignMatrix I ℂ) *
      (symplecticSignMatrix I ℂ * g.val * symplecticSignMatrix I ℂ) =
    g.val * (Complex.I • symplecticSignMatrix I ℂ)
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc
    _ = (symplecticSignMatrix I ℂ * symplecticSignMatrix I ℂ) * g.val *
        symplecticSignMatrix I ℂ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [symplecticSignMatrix_square, Matrix.one_mul]

end ClassicalFPP
