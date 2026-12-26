import ClassicalFPP.SectionFourPlaneCompactGroup
import ClassicalFPP.SectionFourPlaneDiscreteSeriesWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothSymmetricPower
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Compact orthogonal constituents for the plane discrete-series strings. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- The defining real matrix of the actual orthogonal plane. -/
def planeDiscreteRealMatrix :
    planeOriginalPlaneCompact →* Matrix (Fin 2) (Fin 2) ℝ :=
  (Units.coeHom (Matrix (Fin 2) (Fin 2) ℝ)).comp
    planeOriginalPlaneCompact.subtype

/-- Complexification of the defining matrix of the actual orthogonal plane. -/
def planeDiscreteCompactMatrix :
    planeOriginalPlaneCompact →* Matrix (Fin 2) (Fin 2) ℂ :=
  ((algebraMap ℝ ℂ).mapMatrix.toMonoidHom).comp planeDiscreteRealMatrix

@[simp] theorem planeDiscreteCompactMatrix_apply
    (g : planeOriginalPlaneCompact) (i j : Fin 2) :
    planeDiscreteCompactMatrix g i j = (g.val.val i j : ℂ) := rfl

/-- The defining complex representation of the actual orthogonal plane. -/
def planeDiscreteDefiningRepresentation :
    Representation ℂ planeOriginalPlaneCompact (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ]
    Module.End ℂ (Fin 2 → ℂ)).toAlgHom.toMonoidHom.comp
      planeDiscreteCompactMatrix

/-- The two complex eigenvectors of the standard plane rotation. -/
def planeDiscreteDefiningPositive : Fin 2 → ℂ := ![1, Complex.I]

def planeDiscreteDefiningNegative : Fin 2 → ℂ := ![1, -Complex.I]

theorem planeDiscreteDefining_reflection_positive :
    planeDiscreteDefiningRepresentation planeOriginalPlaneReflection
      planeDiscreteDefiningPositive = planeDiscreteDefiningNegative := by
  ext i
  fin_cases i <;>
    simp [planeDiscreteDefiningRepresentation, planeDiscreteCompactMatrix,
      planeDiscreteRealMatrix, planeDiscreteDefiningPositive,
      planeDiscreteDefiningNegative, planeOriginalPlaneReflection_val,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

theorem planeDiscreteDefining_reflection_negative :
    planeDiscreteDefiningRepresentation planeOriginalPlaneReflection
      planeDiscreteDefiningNegative = planeDiscreteDefiningPositive := by
  ext i
  fin_cases i <;>
    simp [planeDiscreteDefiningRepresentation, planeDiscreteCompactMatrix,
      planeDiscreteRealMatrix, planeDiscreteDefiningPositive,
      planeDiscreteDefiningNegative, planeOriginalPlaneReflection_val,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

/-- Every symmetric power of the defining orthogonal-plane representation
has the expected action on pure symmetric tensors. -/
theorem exists_planeDiscreteSymmetricPower (j : ℕ) :
    ∃ R : Representation ℂ planeOriginalPlaneCompact
        (Sym[ℂ]^j (Fin 2 → ℂ)),
      ∀ g (x : Fin j → (Fin 2 → ℂ)),
        R g (SymmetricPower.tprod ℂ x) =
          SymmetricPower.tprod ℂ
            (planeDiscreteDefiningRepresentation g ∘ x) :=
  exists_symmetricPower_representation planeDiscreteDefiningRepresentation j

/-- Reflection exchanges the two pure extreme vectors in every symmetric
power of the defining orthogonal-plane representation. -/
theorem exists_planeDiscreteSymmetricPower_reflection (j : ℕ) :
    ∃ R : Representation ℂ planeOriginalPlaneCompact
        (Sym[ℂ]^j (Fin 2 → ℂ)),
      R planeOriginalPlaneReflection
          (SymmetricPower.tprod ℂ (fun _ : Fin j => planeDiscreteDefiningPositive)) =
        SymmetricPower.tprod ℂ (fun _ : Fin j => planeDiscreteDefiningNegative) ∧
      R planeOriginalPlaneReflection
          (SymmetricPower.tprod ℂ (fun _ : Fin j => planeDiscreteDefiningNegative)) =
        SymmetricPower.tprod ℂ (fun _ : Fin j => planeDiscreteDefiningPositive) := by
  obtain ⟨R, hR⟩ := exists_planeDiscreteSymmetricPower j
  refine ⟨R, ?_, ?_⟩
  · rw [hR]
    simp [Function.comp_def, planeDiscreteDefining_reflection_positive]
  · rw [hR]
    simp [Function.comp_def, planeDiscreteDefining_reflection_negative]

end ClassicalFPP.SectionFour.RealPlane
