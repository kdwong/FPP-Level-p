import AlgebraicFPP.UnitaryCompactRealization
import ClassicalFPP.SectionSixCompactUnitaryPointImage
import AlgebraicFPP.Symplectic.SiegelMatrixCoordinates
import AlgebraicFPP.Symplectic.UnitaryCoordinateChange
import Batteries.Tactic.OpenPrivate

/-! The standard product of compact unitary groups in arbitrary matrix coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
open SectionFive SectionSix ABPTV
open scoped OriginalCompactLeviRealPoints

open private ClassicalFPP.SectionFive.unitary_blocks_conjugate
  from AlgebraicFPP.Symplectic.SiegelMatrixCoordinates

/-- Real points of the two standard compact factors. -/
def compactProduct (p q : ℕ) : CompactRealization (CompactUnitaryFactorAlgebra p q) where
  K := originalCompactLeviMatrixGroup (p+q) (compactFactorSignedLevel p q 1) ℝ
  point := (compactLeviPointsEquiv _ _ ℝ).symm.toMonoidHom
  separating := compactLeviRealPointHom_separating _ _
  regular := continuous_compactLeviRealPointHom_evaluation _ _

private theorem unitary_inverse_blocks (a : Matrix.GeneralLinearGroup (Fin p) ℂ)
    (b : Matrix.GeneralLinearGroup (Fin q) ℂ) (hu : unitaryBlockDiagonal a.val b.val ∈
      unitary (UnitaryMatrixLie p q)) :
    a.val = (a⁻¹).val.conjTranspose ∧ b.val = (b⁻¹).val.conjTranspose := by
  let X := unitaryBlockDiagonal a.val b.val
  let Y := unitaryBlockDiagonal (a⁻¹).val (b⁻¹).val
  have hi : X * Y = 1 := by
    unfold X Y unitaryBlockDiagonal
    rw [Matrix.submatrix_mul_equiv,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Units.mul_inv,
      Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]
  have h : X.conjTranspose * X = 1 := hu.1
  have he : X.conjTranspose = Y := by
    calc
      _ = X.conjTranspose * (X * Y) := by rw [hi,mul_one]
      _ = Y := by rw [← mul_assoc,h,one_mul]
  exact ClassicalFPP.SectionFive.unitary_blocks_conjugate p q _ _ _ _
    ((Matrix.conjTranspose_conjTranspose X).symm.trans (congrArg Matrix.conjTranspose he))

/-- The compact conjugation fixes every pair of unitary matrices in
the prescribed compact coordinates. -/
theorem real_product_fixed (f : CompactUnitaryFactorAlgebra p q →ₐ[ℝ] ℝ) :
    let φ := C.compact.coordinateChange (compactUnitaryFactorCoordinates p q)
    let u := toConv ((complexPoint _ f).comp φ.toBialgHom.toAlgHom)
    F.conjugation.coordinate.point u = u := by
  intro φ u
  have h : C.compact.points u = (compactUnitaryFactorCoordinates p q).points
      (toConv (complexPoint _ f)) :=
    C.compact.change_points _ (toConv (complexPoint _ f))
  have hu : unitaryBlockDiagonal (C.compact.points u).1.val (C.compact.points u).2.val ∈
      unitary (UnitaryMatrixLie p q) := by
    rw [h, ← compactUnitaryUniversal_point p q (toConv (complexPoint _ f))]
    have e := compactUnitaryPointMatrix_unitary p q f
    rw [compactUnitaryPointMatrix, compactUnitaryDefiningRepresentation_point] at e
    exact e
  have hi := unitary_inverse_blocks _ _ hu
  have hr := C.compactConjugation u
  simp only [← Matrix.GeneralLinearGroup.coe_inv] at hr
  apply C.compact.points.injective
  exact Prod.ext (Units.ext (hr.1.trans hi.1.symm)) (Units.ext (hr.2.trans hi.2.symm))

end UnitaryMatrixCoordinates

end ClassicalFPP
