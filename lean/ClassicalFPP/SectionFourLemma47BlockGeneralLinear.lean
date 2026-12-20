import ClassicalFPP.SectionFourCompactBlockUnits

/-! The compact general linear block subgroup in the coordinates
of the enlarged lowest weight. -/

noncomputable section

open Matrix

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- The complexified block unitary group. The first factor is the
residual block and the indexed factors are the planes and lines. -/
abbrev lemma47BlockGeneralLinearGroup :=
  Matrix.GeneralLinearGroup Z ℂ × (∀ j, Matrix.GeneralLinearGroup (I j) ℂ)

private def blockGeneralLinearUnit (A : ∀ j, Matrix.GeneralLinearGroup (I j) ℂ) :
    Matrix.GeneralLinearGroup (Sigma I) ℂ :=
  ⟨Matrix.blockDiagonal' (fun j ↦ (A j).val),
    Matrix.blockDiagonal' (fun j ↦ ((A j)⁻¹).val),
    by
      rw [← Matrix.blockDiagonal'_mul]
      simp only [Units.mul_inv, ← Pi.one_def, Matrix.blockDiagonal'_one],
    by
      rw [← Matrix.blockDiagonal'_mul]
      simp only [Units.inv_mul, ← Pi.one_def, Matrix.blockDiagonal'_one]⟩

/-- The block subgroup embedded in the original general linear
coordinates with the indicated ordering of the axes. -/
def lemma47BlockGeneralLinearEmbedding {n : ℕ} (e : Z ⊕ Sigma I ≃ Fin n) :
    lemma47BlockGeneralLinearGroup (Z := Z) I →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  { toFun x := Units.map E.toMonoidHom
      (compactBlockDiagonalUnit x.1 (blockGeneralLinearUnit I x.2))
    map_one' := by
      apply Units.ext
      change E (Matrix.fromBlocks 1 0 0 (Matrix.blockDiagonal' (1 : ∀ j, Matrix (I j) (I j) ℂ))) = 1
      rw [Matrix.blockDiagonal'_one, Matrix.fromBlocks_one, map_one]
    map_mul' x y := by
      apply Units.ext
      change E (Matrix.fromBlocks (x.1.val * y.1.val) 0 0
        (Matrix.blockDiagonal' (fun j ↦ (x.2 j).val * (y.2 j).val))) =
        E (Matrix.fromBlocks x.1.val 0 0 (Matrix.blockDiagonal' (fun j ↦ (x.2 j).val))) *
          E (Matrix.fromBlocks y.1.val 0 0 (Matrix.blockDiagonal' (fun j ↦ (y.2 j).val)))
      rw [← map_mul, Matrix.blockDiagonal'_mul, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] }

theorem lemma47BlockGeneralLinearEmbedding_matrix {n : ℕ} (e : Z ⊕ Sigma I ≃ Fin n)
    (x : lemma47BlockGeneralLinearGroup (Z := Z) I) :
    (lemma47BlockGeneralLinearEmbedding I e x).val.submatrix e e =
      Matrix.fromBlocks x.1.val 0 0 (Matrix.blockDiagonal' (fun j ↦ (x.2 j).val)) :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).symm_apply_apply _

theorem lemma47BlockGeneralLinearEmbedding_injective {n : ℕ} (e : Z ⊕ Sigma I ≃ Fin n) :
    Function.Injective (lemma47BlockGeneralLinearEmbedding I e) := by
  intro x y h
  have he := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ ↦ g.val.submatrix e e) h
  rw [lemma47BlockGeneralLinearEmbedding_matrix, lemma47BlockGeneralLinearEmbedding_matrix] at he
  apply Prod.ext
  · exact Units.ext (congrArg Matrix.toBlocks₁₁ he)
  · funext i
    apply Units.ext
    have hx := congrArg (fun X : Matrix (Z ⊕ Sigma I) (Z ⊕ Sigma I) ℂ ↦
      Matrix.blockDiag' X.toBlocks₂₂ i) he
    simpa only [Matrix.toBlocks_fromBlocks₂₂, Matrix.blockDiag'_blockDiagonal'] using hx

end ClassicalFPP.SectionFour
