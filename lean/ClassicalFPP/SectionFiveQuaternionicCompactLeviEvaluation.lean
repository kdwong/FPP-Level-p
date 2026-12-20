import ClassicalFPP.SectionFiveQuaternionicCompactEquivalence
import ClassicalFPP.SectionFourScalarCompactInverse

/-! Evaluation of a complexified compact quaternionic factor on a general-linear Levi matrix. -/

noncomputable section

set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Langlands.ClassicalAndExceptionalGroups ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (r : ℕ) {S : Type} [CommRing S] [Algebra ℂ S]

/-- Evaluation of the original compact factor on an arbitrary point of
its full complex symplectic group. -/
def quaternionicCompactComplexEval
    (g : Matrix.symplecticGroup (Fin r) S) :
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) →ₐ[ℂ] S :=
  (symplecticEval ℂ r g.val g.property).comp
      (quaternionicCompactSymplecticHopfEquiv r).toAlgEquiv.symm.toAlgHom

/-- The defining matrix evaluates to the symplectic Levi matrix. -/
theorem quaternionicCompactComplexEval_matrix
    (g : Matrix.symplecticGroup (Fin r) S) :
    toSymplecticBlocks r S
      ((quaternionicCompactUniversal r).val.map
        (quaternionicCompactComplexEval r g)) = g.val := by
  change toSymplecticBlocks r S
      ((quaternionicCompactUniversal r).val.map
        ((symplecticEval ℂ r g.val g.property).comp
            (quaternionicCompactReverseHom r))) = _
  rw [AlgHom.coe_comp, ← Matrix.map_map, quaternionicCompactReverseHom_upper]
  rw [← toSymplecticBlocks_map]
  exact symplecticGenericBlockMatrix_map_eval ℂ r g.val g.property

/-- Evaluation on the general-linear Levi, as a specialization of the
full symplectic evaluation. -/
def quaternionicCompactLeviComplexEval
    (g : Matrix.GeneralLinearGroup (Fin r) S) :
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) →ₐ[ℂ] S :=
  quaternionicCompactComplexEval r ⟨scalarSymplecticLeviMatrix g, scalarSymplecticLeviMatrix_mem g⟩

theorem quaternionicCompactLeviComplexEval_matrix
    (g : Matrix.GeneralLinearGroup (Fin r) S) :
    toSymplecticBlocks r S
      ((quaternionicCompactUniversal r).val.map
        (quaternionicCompactLeviComplexEval r g)) = scalarSymplecticLeviMatrix g :=
  quaternionicCompactComplexEval_matrix r _

end ClassicalFPP.SectionFive
