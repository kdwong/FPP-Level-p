import ClassicalFPP.SymplecticLineProduct
import ClassicalFPP.SymplecticSignConjugation
import ClassicalFPP.PairedSplitBlockCentralizer

/-! Independent symplectic line factors preserve their paired split weights. -/

noncomputable section
open Matrix

set_option autoImplicit false

namespace ClassicalFPP

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- A line weight is repeated on its two defining coordinates. -/
def symplecticLineWeightMatrix (d : I → R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  Matrix.diagonal (Sum.elim d d)

private theorem lineWeight_blockDiagonal (d : I → R) :
    Matrix.reindexRingEquiv R (symplecticLineIndices I)
        (Matrix.blockDiagonal (fun i : I ↦ d i • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R))) =
      symplecticLineWeightMatrix d := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, symplecticLineIndices,
      Matrix.blockDiagonal_apply, symplecticLineWeightMatrix, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, hij]

/-- Each independent line action commutes with every prescribed scalar
weight on those lines. -/
theorem symplecticLineProduct_commutes_weight
    (g : I → Matrix.symplecticGroup (Fin 1) R) (d : I → R) :
    Commute (symplecticLineProduct I R g).val (symplecticLineWeightMatrix d) := by
  change (symplecticLineProduct I R g).val * symplecticLineWeightMatrix d =
    symplecticLineWeightMatrix d * (symplecticLineProduct I R g).val
  let E := Matrix.reindexRingEquiv R (symplecticLineIndices I)
  have h : Matrix.blockDiagonal (fun i ↦ (g i).val) *
      Matrix.blockDiagonal (fun i : I ↦ d i • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)) =
      Matrix.blockDiagonal (fun i : I ↦ d i • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)) *
        Matrix.blockDiagonal (fun i ↦ (g i).val) := by
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext i
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have he := congrArg E h
  simpa only [map_mul, E, lineWeight_blockDiagonal, symplecticLineProduct,
    MonoidHom.coe_mk, OneHom.coe_mk, symplecticLineProductMatrix] using he

/-- The independent line factors, their prescribed negative conjugates,
and every residual symplectic factor centralize the paired split block. -/
theorem symplecticLineProduct_centralizes_pairedSplit
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    (g : I → Matrix.symplecticGroup (Fin 1) R) (T : Matrix Z Z R) (d : I → R) :
    Commute
      (pairedCompactBlock (symplecticLineProduct I R g).val T (symplecticSignMatrix I R))
      (pairedWeightedSplitBlock (Z := Z) (symplecticLineWeightMatrix d) (symplecticSignMatrix I R)) :=
  pairedCompactBlock_commutes_split _ T _ _ (symplecticSignMatrix_square I R)
    (symplecticLineProduct_commutes_weight g d)

end ClassicalFPP
