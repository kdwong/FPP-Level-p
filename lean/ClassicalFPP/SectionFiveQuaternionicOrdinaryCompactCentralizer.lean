import ClassicalFPP.SectionFiveQuaternionicOrdinarySplitCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProduct

/-! The prescribed compact product centralizes the original quaternionic split element. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ) (R : Type*) [CommRing R]

private theorem split_coordinates_compact_blocks
    (L : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R)
    (T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)
    (N : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) :
    quaternionicOrdinarySplitMatrixCoordinates s m R
      ((quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) R).symm
        (Matrix.fromBlocks
          (symplecticCoordinateReindex finSumFinEquiv
            ((quaternionicCompactBlockCoordinatesRing (Fin s) (Fin m) R).symm
              (Matrix.fromBlocks L 0 0 T))) 0 0 N)) =
      Matrix.fromBlocks (Matrix.fromBlocks L 0 0 T) 0 0 N := by
  ext (((i | i) | (z | z)) | (i | i)) (((j | j) | (w | w)) | (j | j)) <;>
    simp [quaternionicOrdinarySplitMatrixCoordinates, quaternionicOrdinarySplitIndices,
      quaternionicCompactBlockCoordinatesRing, symplecticCoordinateReindex,
      Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.fromBlocks]

/-- The defining matrix of the prescribed compact product, in the
original signature coordinates. -/
def quaternionicOrdinaryCompactProductMatrix
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :=
  (quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) R).symm
    (Matrix.fromBlocks (quaternionicOrdinaryCompactProductHom s m R g).1.val 0 0
      (quaternionicOrdinaryCompactProductHom s m R g).2.val)

/-- The prescribed product has the paired block form, including the
fixed negative sign conjugation. -/
theorem quaternionicOrdinaryCompactProductMatrix_coordinates
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    quaternionicOrdinarySplitMatrixCoordinates s m R
      (quaternionicOrdinaryCompactProductMatrix s m R g) =
      pairedCompactBlock (symplecticLineProduct (Fin s) R g.1).val g.2.val
        (symplecticSignMatrix (Fin s) R) :=
  split_coordinates_compact_blocks s m R _ _ _

/-- Every element of the prescribed compact product commutes with
the original split operator. -/
theorem quaternionicOrdinaryCompactProductMatrix_commutes_split
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
    (d : Fin s → ℝ) :
    Commute (quaternionicOrdinaryCompactProductMatrix s m ℂ g)
      (quaternionicResidualSplitElement s m d).val.val := by
  apply (quaternionicOrdinarySplitMatrixCoordinates s m ℂ).injective
  change quaternionicOrdinarySplitMatrixCoordinates s m ℂ (_ * _) =
    quaternionicOrdinarySplitMatrixCoordinates s m ℂ (_ * _)
  simp only [map_mul, quaternionicOrdinaryCompactProductMatrix_coordinates,
    quaternionicResidualSplitElement_paired_blocks]
  exact (symplecticLineProduct_centralizes_pairedSplit g.1 g.2.val
    (fun i ↦ (d i : ℂ))).eq

end ClassicalFPP.SectionFive
