import ClassicalFPP.SectionFiveQuaternionicLineCoordinates
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases

/-! Quaternionic line matrices, their real-form equation and reduced norm. -/

noncomputable section
open Matrix
open scoped Quaternion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

local notation "I" => Fin 1 ⊕ Fin 1

/-- Left multiplication by a quaternion in the prescribed two-dimensional
complex coordinates: the columns are $(z,w)$ and $(-\bar w,\bar z)$. -/
def quaternionicLineLeftMatrix (q : ℍ) : Matrix I I ℂ :=
  Matrix.fromBlocks (fun _ _ : Fin 1 ↦ (quaternionComplexCoordinates q).1)
    (fun _ _ : Fin 1 ↦ -star (quaternionComplexCoordinates q).2)
    (fun _ _ : Fin 1 ↦ (quaternionComplexCoordinates q).2)
    (fun _ _ : Fin 1 ↦ star (quaternionComplexCoordinates q).1)

/-- The quaternionic reality equation is exactly the matrix form of
left multiplication by a quaternion, in the prescribed coordinates. -/
theorem quaternionicLineLeftMatrix_range_iff (M : Matrix I I ℂ) :
    M * Matrix.J (Fin 1) ℂ =
        Matrix.J (Fin 1) ℂ * M.map (starRingEnd ℂ) ↔
      ∃ q : ℍ, quaternionicLineLeftMatrix q = M := by
  constructor
  · intro h
    let q := quaternionComplexCoordinates.symm (M (.inl 0) (.inl 0), M (.inr 0) (.inl 0))
    have hc := quaternionComplexCoordinates.apply_symm_apply
      (M (.inl 0) (.inl 0), M (.inr 0) (.inl 0))
    have h00 := congrArg (fun X : Matrix I I ℂ ↦ X (.inl 0) (.inl 0)) h
    have h10 := congrArg (fun X : Matrix I I ℂ ↦ X (.inr 0) (.inl 0)) h
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks] at h00 h10
    refine ⟨q, ?_⟩
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp only [quaternionicLineLeftMatrix, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · exact congrArg Prod.fst hc
    · exact (congrArg (fun z : ℂ × ℂ ↦ -star z.2) hc).trans h00.symm
    · exact congrArg Prod.snd hc
    · exact (congrArg (fun z : ℂ × ℂ ↦ star z.1) hc).trans h10.symm
  · rintro ⟨q, rfl⟩
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [quaternionicLineLeftMatrix, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks]

/-- The determinant of the defining complex matrix is exactly the
reduced quaternionic norm. -/
theorem quaternionicLineLeftMatrix_det (q : ℍ) :
    Matrix.det (quaternionicLineLeftMatrix q) = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [← Matrix.det_reindex_self (finSumFinEquiv : I ≃ Fin 2), Matrix.det_fin_two]
  change (quaternionComplexCoordinates q).1 * star (quaternionComplexCoordinates q).1 -
    (-star (quaternionComplexCoordinates q).2) * (quaternionComplexCoordinates q).2 = _
  change (⟨q.re, q.imI⟩ : ℂ) * star (⟨q.re, q.imI⟩ : ℂ) -
    (-star (⟨q.imJ, -q.imK⟩ : ℂ)) * (⟨q.imJ, -q.imK⟩ : ℂ) = _
  apply Complex.ext <;>
    simp [Quaternion.normSq_def', pow_two, Complex.mul_re, Complex.mul_im] <;>
    ring

end ClassicalFPP.SectionFive
