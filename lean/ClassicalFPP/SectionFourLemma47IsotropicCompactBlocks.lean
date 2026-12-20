import ClassicalFPP.SectionFourLemma47NativeCompactBlocks
import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourPlaneIsotropicConjugation

/-! The isotropic axes of the enlarged compact split factors. -/

noncomputable section

open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "U" => Fin m ⊕ Sigma I₀

/-- The change to the prescribed isotropic axes on each plane, acting
as the identity on the residual block and on each line. -/
def lemma47CompactFrameBlock : (i : J₀) → Matrix (I₀ i) (I₀ i) ℂ
  | .inl _ => planeIsotropicChange
  | .inr _ => 1

/-- The inverse change of axes on the split factors. -/
def lemma47CompactFrameBlockInverse : (i : J₀) → Matrix (I₀ i) (I₀ i) ℂ
  | .inl _ => planeIsotropicChangeInverse
  | .inr _ => 1

private theorem frameBlockInverse_mul (i : J₀) :
    lemma47CompactFrameBlockInverse i * lemma47CompactFrameBlock i = 1 :=
  match i with
  | .inl _ => planeIsotropicChange_inverse_mul
  | .inr _ => one_mul 1

local notation "Q₀" => (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0
  (Matrix.blockDiagonal' (@lemma47CompactFrameBlock R j b)))
local notation "Q₁" => (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0
  (Matrix.blockDiagonal' (@lemma47CompactFrameBlockInverse R j b)))

private theorem frameInverse_mul : (Q₁) * (Q₀) = (1 : Matrix U U ℂ) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [← Matrix.blockDiagonal'_mul]
  simp only [frameBlockInverse_mul, ← Pi.one_def, Matrix.blockDiagonal'_one, Matrix.fromBlocks_one]

/-- The blockwise isotropic frame as a general linear point in the
ambient compact coordinates. -/
def lemma47CompactIsotropicFrame (e : U ≃ Fin n) : Matrix.GeneralLinearGroup (Fin n) ℂ := by
  let F := Matrix.reindexAlgEquiv ℂ ℂ e
  have h : F (Q₁) * F (Q₀) = 1 :=
    (F.map_mul (Q₁) (Q₀)).symm.trans (congrArg F (frameInverse_mul (R := R) (j := j) (b := b) (m := m)))
      |>.trans F.map_one
  exact ⟨F (Q₀), F (Q₁), mul_eq_one_comm.mp h, h⟩

private theorem frame_conjugation (H : Matrix (Fin m) (Fin m) ℂ)
    (X : ∀ i : J₀, Matrix (I₀ i) (I₀ i) ℂ) :
    (Q₁) * Matrix.fromBlocks H 0 0 (Matrix.blockDiagonal' X) * (Q₀) =
      Matrix.fromBlocks H 0 0
        (Matrix.blockDiagonal' fun i ↦ lemma47CompactFrameBlockInverse i * X i *
          lemma47CompactFrameBlock i) := by
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.blockDiagonal'_mul]

/-- Conjugation by the isotropic frame acts on each nonzero block by its prescribed change of axes. -/
theorem lemma47CompactIsotropicFrame_on_blockMatrix (e : U ≃ Fin n) (X : Matrix (Fin n) (Fin n) ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) (Z : ∀ i : J₀, Matrix (I₀ i) (I₀ i) ℂ)
    (h : X.submatrix e e = Matrix.fromBlocks H 0 0 (Matrix.blockDiagonal' Z)) :
    (((lemma47CompactIsotropicFrame e)⁻¹).val * X * (lemma47CompactIsotropicFrame e).val).submatrix e e =
      Matrix.fromBlocks H 0 0 (Matrix.blockDiagonal' fun i ↦
        lemma47CompactFrameBlockInverse i * Z i * lemma47CompactFrameBlock i) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  change E.symm (E (Q₁) * X * E (Q₀)) = _
  rw [map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  have hX : E.symm X = X.submatrix e e := rfl
  rw [hX, h]
  exact frame_conjugation _ _

end ClassicalFPP.SectionFour
