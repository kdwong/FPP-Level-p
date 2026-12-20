import ClassicalFPP.SectionFiveQuaternionicSplitElement
import ClassicalFPP.SectionFiveQuaternionicCompactBlocks
import ClassicalFPP.SymplecticLineProductWeights

/-! The original quaternionic split operator in line, residual, and negative coordinates. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive

/-- The prescribed reordering first separates the two compact factors,
and then separates the positive line and residual coordinates. -/
def quaternionicOrdinarySplitIndices (s m : ℕ) :
    ((Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)) ≃
      (((Fin s ⊕ Fin s) ⊕ (Fin m ⊕ Fin m)) ⊕ (Fin s ⊕ Fin s)) :=
  (Equiv.sumSumSumComm (Fin (s + m)) (Fin s) (Fin (s + m)) (Fin s)).trans
    (Equiv.sumCongr
      ((Equiv.sumCongr (finSumFinEquiv (m := s) (n := m)).symm
        (finSumFinEquiv (m := s) (n := m)).symm).trans
          (Equiv.sumSumSumComm (Fin s) (Fin m) (Fin s) (Fin m)))
      (Equiv.refl (Fin s ⊕ Fin s)))

/-- The same prescribed reordering on matrices over every commutative ring. -/
def quaternionicOrdinarySplitMatrixCoordinates (s m : ℕ) (R : Type*) [CommRing R] :=
  Matrix.reindexAlgEquiv R R (quaternionicOrdinarySplitIndices s m)

private theorem split_tail_ne_head (s m : ℕ) (i : Fin m) (j : Fin s) :
    i.natAdd s ≠ j.castAdd m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

private theorem split_head_ne_tail (s m : ℕ) (i : Fin s) (j : Fin m) :
    i.castAdd m ≠ j.natAdd s := (split_tail_ne_head s m j i).symm

/-- In the original prescribed coordinates, the real split element is
exactly the paired weighted split block, with zero residual block. -/
theorem quaternionicResidualSplitElement_paired_blocks (s m : ℕ) (d : Fin s → ℝ) :
    quaternionicOrdinarySplitMatrixCoordinates s m ℂ
      (quaternionicResidualSplitElement s m d).val.val =
      pairedWeightedSplitBlock (Z := Fin m ⊕ Fin m)
        (symplecticLineWeightMatrix (fun i ↦ (d i : ℂ))) (symplecticSignMatrix (Fin s) ℂ) := by
  ext (((i | i) | (z | z)) | (i | i)) (((j | j) | (w | w)) | (j | j)) <;>
    simp [quaternionicOrdinarySplitMatrixCoordinates, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
      quaternionicOrdinarySplitIndices, quaternionicResidualSplitElement, quaternionicCrossSplitElement,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      quaternionicResidualSplitBlock, pairedWeightedSplitBlock,
      symplecticLineWeightMatrix, symplecticSignMatrix,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.fromBlocks,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Fin.castAdd_inj, split_tail_ne_head, split_head_ne_tail, apply_ite, eq_comm] <;>
    split_ifs <;> simp_all

end ClassicalFPP.SectionFive
