import ClassicalFPP.SectionFiveQuaternionicOrdinaryProductForms
import ClassicalFPP.QuaternionicLinePairForm
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The independent real-form equations on the residual and quaternionic line factors. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "I" => Fin 1 ⊕ Fin 1

/-- A full complex Levi product preserves the original transformed
signature precisely when its residual symplectic block is unitary and
every positive line block is quaternionic. -/
theorem quaternionicOrdinaryProductMatrix_preserves_iff
    (A : Matrix.symplecticGroup (Fin m) ℂ)
    (g : ∀ _ : Fin s, Matrix.GeneralLinearGroup I ℂ) :
    let M := Matrix.fromBlocks A.val 0 0 (Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i ↦ (g i).val)) 0 0
        (Matrix.blockDiagonal' (fun i ↦ ((g i)⁻¹).val.transpose)))
    let H := quaternionicOrdinaryProductSignatureForm s m
    M.conjTranspose * H * M = H ↔
      A.val ∈ Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ ∧
        ∀ i, (g i).val * Matrix.J (Fin 1) ℂ =
          Matrix.J (Fin 1) ℂ * (g i).val.map (starRingEnd ℂ) := by
  intro M H
  simp_rw [← quaternionicLinePair_preserves_iff]
  have hfamily (U V : Fin s → Matrix I I ℂ) : U = V ↔ ∀ i, U i = V i := funext_iff
  simp only [M, H, quaternionicOrdinaryProductSignatureForm,
    Matrix.mem_unitaryGroup_iff', Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.fromBlocks_inj,
    true_and, and_true, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_neg, ← Matrix.blockDiagonal'_mul,
    Matrix.blockDiagonal'_inj, hfamily, forall_and]
  rfl

end ClassicalFPP.SectionFive
