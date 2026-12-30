import ClassicalFPP.SectionFourDefiningDeterminantSelection

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

theorem unitarySignatureMatrix_square (p q : ℕ) :
    unitarySignatureMatrix p q * unitarySignatureMatrix p q = 1 := by
  unfold unitarySignatureMatrix unitaryBlockDiagonal
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_one, neg_mul_neg, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  (C : UnitaryMatrixCoordinates F)

/-- The prescribed unitary real conjugation negates the conjugate trace. -/
theorem unitaryLieConjugation_trace (x : g) :
    (C.lie (F.conjugation.lie x)).trace = -conj (C.lie x).trace := by
  rw [C.lieConjugation, Matrix.trace_neg, Matrix.trace_mul_cycle,
    unitarySignatureMatrix_square, one_mul, Matrix.trace_conjTranspose]
  rfl

private theorem unitaryCompactCoordinateMatrix_det_atPoint
    (p₀ : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) :
    (C.compactCoordinateMatrix.map p₀.ofConv).det =
      ((C.compact.points p₀).1 : Matrix (Fin p) (Fin p) ℂ).det *
        ((C.compact.points p₀).2 : Matrix (Fin q) (Fin q) ℂ).det := by
  rw [unitaryCompactCoordinateMatrix_eval, unitaryBlockDiagonal,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

/-- The original compact determinant is unitary for the prescribed
coordinate conjugation, at every complex point paired with its conjugate. -/
theorem unitaryCompactDeterminant_conjugate_mul
    (p₀ : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) :
    conj ((C.compactCoordinateMatrix.map (F.conjugation.coordinate.point p₀).ofConv).det) *
      (C.compactCoordinateMatrix.map p₀.ofConv).det = 1 := by
  rw [unitaryCompactCoordinateMatrix_det_atPoint, unitaryCompactCoordinateMatrix_det_atPoint,
    (C.compactConjugation p₀).1, (C.compactConjugation p₀).2,
    Matrix.det_conjTranspose, Matrix.det_conjTranspose]
  simp only [map_mul, Complex.star_def, Complex.conj_conj]
  have hA : (((C.compact.points p₀).1 : Matrix (Fin p) (Fin p) ℂ)⁻¹).det *
      ((C.compact.points p₀).1 : Matrix (Fin p) (Fin p) ℂ).det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (C.compact.points p₀).1.isUnit), Matrix.det_one]
  have hB : (((C.compact.points p₀).2 : Matrix (Fin q) (Fin q) ℂ)⁻¹).det *
      ((C.compact.points p₀).2 : Matrix (Fin q) (Fin q) ℂ).det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (C.compact.points p₀).2.isUnit), Matrix.det_one]
  calc
    _ = ((((C.compact.points p₀).1 : Matrix (Fin p) (Fin p) ℂ)⁻¹).det *
          ((C.compact.points p₀).1 : Matrix (Fin p) (Fin p) ℂ).det) *
        ((((C.compact.points p₀).2 : Matrix (Fin q) (Fin q) ℂ)⁻¹).det *
          ((C.compact.points p₀).2 : Matrix (Fin q) (Fin q) ℂ).det) := by ring
    _ = 1 := by rw [hA, hB, one_mul]

/-- The ambient determinant character is unitary by the actual unitary
pair coordinates; no auxiliary invariant form on a defining module is assumed. -/
theorem unitaryAmbientDeterminantCharacter_unitary (χ : PairCharacter P) (n : ℕ)
    (htrace : ∀ x, χ.differential x = (n : ℂ) * (C.lie x).trace)
    (hpoint : ∀ f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      f (χ.value : ℂ ⊗[ℝ] A₀) = (C.compactCoordinateMatrix.map f).det ^ n) :
    χ.IsUnitary F.conjugation := by
  constructor
  · intro x
    rw [htrace, htrace, unitaryLieConjugation_trace, map_mul, map_natCast, mul_neg]
  · intro p₀
    rw [hpoint, hpoint, map_pow, ← mul_pow, unitaryCompactDeterminant_conjugate_mul C, one_pow]

/-- The constructed determinant twist of the actual defining joint module
is unitary solely from its original defining matrices and prescribed real form. -/
theorem unitaryDefiningDeterminantCharacter_unitary
    (E : Representations.{u} P) [FiniteDimensional ℂ E.V]
    (b : Module.Basis (Fin (p + q)) ℂ E.V)
    (hlie : ∀ x, LinearMap.toMatrix b b (E.action x) = C.lie x)
    (hpoint : ∀ f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      LinearMap.toMatrix b b (ClassicalFPP.RationalComodule.atPoint f E.coaction) =
        C.compactCoordinateMatrix.map f)
    (n : ℕ) : (pairDeterminantCharacter E n).IsUnitary F.conjugation := by
  obtain ⟨ht, hp⟩ := unitaryDefiningDeterminant_character E b hlie hpoint n
  exact unitaryAmbientDeterminantCharacter_unitary C (pairDeterminantCharacter E n) n ht hp

end ClassicalFPP.SectionFour
