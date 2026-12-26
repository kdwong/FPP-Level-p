import ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation

/-! The two symplectic matrix factors of a point of the original compact product. -/

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (p q : ℕ) {S : Type} [CommRing S] [Algebra ℂ S]
  (f : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] S)

def quaternionicCompactLeftPoint : Matrix.symplecticGroup (Fin p) S :=
  ⟨(toSymplecticBlocks p _ (quaternionicCompactUniversal p).val).map
      (f.comp (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom),
    SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic p) _⟩

def quaternionicCompactRightPoint : Matrix.symplecticGroup (Fin q) S :=
  ⟨(toSymplecticBlocks q _ (quaternionicCompactUniversal q).val).map
      (f.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom),
    SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic q) _⟩

theorem quaternionicCompactProductMatrix_factor_points :
    quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
      ((quaternionicCompactProductMatrix p q).map f) =
      Matrix.fromBlocks (quaternionicCompactLeftPoint p q f).val 0 0
        (quaternionicCompactRightPoint p q f).val := by
  simp only [quaternionicCompactLeftPoint, quaternionicCompactRightPoint, toSymplecticBlocks_map]
  convert quaternionicCompactProductMatrix_blocks p q f.toLinearMap using 1 <;> rfl

theorem quaternionicCompactLeftPoint_eval (A : Matrix.symplecticGroup (Fin p) S)
    (B : Matrix.symplecticGroup (Fin q) S) :
    (quaternionicCompactLeftPoint p q (quaternionicCompactProductComplexEval p q A B)).val = A.val := by
  change (toSymplecticBlocks p _ (quaternionicCompactUniversal p).val).map
    ((quaternionicCompactProductComplexEval p q A B).comp
      (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom) = _
  rw [toSymplecticBlocks_map, quaternionicCompactProductComplexEval_left]
  exact quaternionicCompactComplexEval_matrix p A

theorem quaternionicCompactRightPoint_eval (A : Matrix.symplecticGroup (Fin p) S)
    (B : Matrix.symplecticGroup (Fin q) S) :
    (quaternionicCompactRightPoint p q (quaternionicCompactProductComplexEval p q A B)).val = B.val := by
  change (toSymplecticBlocks q _ (quaternionicCompactUniversal q).val).map
    ((quaternionicCompactProductComplexEval p q A B).comp
      (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom) = _
  rw [toSymplecticBlocks_map, quaternionicCompactProductComplexEval_right]
  exact quaternionicCompactComplexEval_matrix q B

variable {T : Type} [CommRing T] [Algebra ℂ T] (g : S →ₐ[ℂ] T)

theorem quaternionicCompactLeftPoint_map :
    (quaternionicCompactLeftPoint p q (g.comp f)).val =
      (quaternionicCompactLeftPoint p q f).val.map g := by
  change _ = ((toSymplecticBlocks p _ (quaternionicCompactUniversal p).val).map _).map g
  rw [Matrix.map_map]
  rfl

theorem quaternionicCompactRightPoint_map :
    (quaternionicCompactRightPoint p q (g.comp f)).val =
      (quaternionicCompactRightPoint p q f).val.map g := by
  change _ = ((toSymplecticBlocks q _ (quaternionicCompactUniversal q).val).map _).map g
  rw [Matrix.map_map]
  rfl

end ClassicalFPP.SectionFive
