import ClassicalFPP.SectionFiveQuaternionicCompactEquivalence
import ClassicalFPP.SectionSixCompactUnitaryRealPoints

/-! Realification of the inverse unitary coordinates preserves the quaternionic form. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem unitary_scalarCompactInverse_realification (U : Matrix.unitaryGroup I ℂ) :
    scalarCompactInverseMatrix (Unitary.toUnits U) =
      (complexMatrixRealification U.val).map (algebraMap ℝ ℂ) := by
  apply (scalarSymplecticCayley (I := I) (S := ℂ)).injective
  rw [scalarCompactInverseMatrix_cayley]
  have hP : scalarSymplecticCayleyMatrix I ℂ = symplecticCayleyMatrix I := by
    ext i j; exact Algebra.algebraMap_self_apply _
  have hR : scalarSymplecticCayleyInverse I ℂ = symplecticCayleyInverse I := by
    ext i j; exact Algebra.algebraMap_self_apply _
  have hX : (complexMatrixRealification U.val).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks (fun i j ↦ ((U.val i j).re : ℂ)) (-(fun i j ↦ ((U.val i j).im : ℂ)))
        (fun i j ↦ ((U.val i j).im : ℂ)) (fun i j ↦ ((U.val i j).re : ℂ)) := by
    ext (i | i) (j | j) <;> simp [complexMatrixRealification]
  rw [scalarSymplecticCayley_apply, hP, hR, hX, symplecticCayley_compact_blocks]
  apply Matrix.ext_iff_blocks.mpr
  refine ⟨?_, rfl, rfl, ?_⟩
  · ext i j
    change U.val i j = ((U.val i j).re : ℂ) + Complex.I * ((U.val i j).im : ℂ)
    simpa only [mul_comm] using (Complex.re_add_im (U.val i j)).symm
  · ext i j
    change star (U.val i j) = ((U.val i j).re : ℂ) - Complex.I * ((U.val i j).im : ℂ)
    apply Complex.ext <;> simp

theorem unitary_realification_compact (U : Matrix.unitaryGroup I ℂ) :
    complexMatrixRealification U.val ∈ Matrix.symplecticGroup I ℝ ∧
      (complexMatrixRealification U.val).transpose * complexMatrixRealification U.val = 1 := by
  have hS := SymplecticGroup.mem_iff.mp (scalarCompactInverseMatrix_symplectic (Unitary.toUnits U))
  have hO := scalarCompactInverseMatrix_orthogonal (Unitary.toUnits U)
  rw [unitary_scalarCompactInverse_realification] at hS hO
  constructor
  · apply SymplecticGroup.mem_iff.mpr
    apply Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
    simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] using hS
  · apply Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero (algebraMap ℝ ℂ)) (map_one (algebraMap ℝ ℂ))] using hO

theorem unitary_symplectic_realification_extra (r : ℕ)
    (U : Matrix.unitaryGroup (Fin (r + r)) ℂ)
    (hU : toSymplecticBlocks r ℂ U.val ∈ Matrix.symplecticGroup (Fin r) ℂ) :
    let X := complexMatrixRealification U.val
    let F := toSymplecticBlocks (r + r) ℝ
      ((quaternionicCompactExtraForm r).map (algebraMap ℝ ℝ))
    X * F * X.transpose = F := by
  have h := symplectic_inverse_compact_extra r (Unitary.toUnits U) hU
  rw [unitary_scalarCompactInverse_realification] at h
  have hF : (toSymplecticBlocks (r + r) ℝ
      ((quaternionicCompactExtraForm r).map (algebraMap ℝ ℝ))).map (algebraMap ℝ ℂ) =
        toSymplecticBlocks (r + r) ℂ ((quaternionicCompactExtraForm r).map (algebraMap ℝ ℂ)) := by
    ext i j
    simp [toSymplecticBlocks]
  apply Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
  simpa only [Matrix.map_mul, Matrix.transpose_map, hF] using h

end ClassicalFPP.SectionFive
