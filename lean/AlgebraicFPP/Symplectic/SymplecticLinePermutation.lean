import ClassicalFPP.SymplecticLineProduct
import ClassicalFPP.SymplecticReindex

/-! Simultaneous permutation of the symplectic planes by an inner automorphism. -/

noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive

variable {I : Type} [Fintype I] [DecidableEq I] (R : Type) [CommRing R] (π : Equiv.Perm I)
local notation "e" => Equiv.sumCongr π π
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) R

/-- A permutation of paired coordinates is symplectic. -/
def pairedPermutation : Matrix.symplecticGroup I R := by
  let p := (1 : M).submatrix (e).symm (Equiv.refl _)
  have ht : p.transpose = (1 : M).submatrix (Equiv.refl _) (e).symm := by
    change (1 : M).transpose.submatrix (Equiv.refl _) (e).symm = _
    rw [Matrix.transpose_one]
  refine ⟨p,SymplecticGroup.mem_iff.mpr ?_⟩
  rw [ht]
  dsimp only [p]
  rw [Matrix.one_submatrix_mul,Matrix.mul_submatrix_one]
  exact symplecticCoordinateReindex_J (S := R) π

theorem pairedPermutation_lines (g : I → Matrix.symplecticGroup (Fin 1) R) :
    pairedPermutation R π * symplecticLineProduct I R g =
      symplecticLineProduct I R (g ∘ π.symm) * pairedPermutation R π := by
  apply Subtype.ext
  let p := (1 : M).submatrix (e).symm (Equiv.refl _)
  change p * symplecticLineProductMatrix I R g =
    symplecticLineProductMatrix I R (g ∘ π.symm) * p
  dsimp only [p]
  rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
  change (symplecticLineProductMatrix I R g).submatrix (e).symm id =
    (symplecticLineProductMatrix I R (g ∘ π.symm)).submatrix id (e)
  ext (i|i) (j|j) <;>
    simp [symplecticLineProductMatrix, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      symplecticLineIndices, Matrix.blockDiagonal_apply, Equiv.symm_apply_eq]

end ClassicalFPP.SectionFive
