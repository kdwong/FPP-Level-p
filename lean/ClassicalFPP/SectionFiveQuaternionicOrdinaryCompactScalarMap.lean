import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactCentralizer

/-! Change of coefficient algebra in the prescribed original compact product matrices. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ) {R S : Type*} [CommRing R] [CommRing S]

/-- Applying a coefficient-ring homomorphism to each prescribed symplectic factor. -/
def quaternionicOrdinaryCompactProductScalarMap (f : R →+* S)
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    (Fin s → Matrix.symplecticGroup (Fin 1) S) × Matrix.symplecticGroup (Fin m) S :=
  (fun i ↦ ⟨(g.1 i).val.map f, SymplecticGroup.map_mem (g.1 i).property f⟩,
    ⟨g.2.val.map f, SymplecticGroup.map_mem g.2.property f⟩)

private theorem line_product_map (f : R →+* S)
    (g : Fin s → Matrix.symplecticGroup (Fin 1) R) :
    (symplecticLineProduct (Fin s) R g).val.map f =
      (symplecticLineProduct (Fin s) S
        (fun i ↦ ⟨(g i).val.map f, SymplecticGroup.map_mem (g i).property f⟩)).val := by
  exact congrArg (fun M ↦ Matrix.reindexRingEquiv S (symplecticLineIndices (Fin s)) M)
    (Matrix.blockDiagonal_map (fun i ↦ (g i).val) f (map_zero f))

/-- The original defining matrix of the product commutes with every change of coefficients. -/
theorem quaternionicOrdinaryCompactProductMatrix_map (f : R →+* S)
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    (quaternionicOrdinaryCompactProductMatrix s m R g).map f =
      quaternionicOrdinaryCompactProductMatrix s m S (quaternionicOrdinaryCompactProductScalarMap s m f g) := by
  apply (quaternionicOrdinarySplitMatrixCoordinates s m S).injective
  change (quaternionicOrdinarySplitMatrixCoordinates s m R
    (quaternionicOrdinaryCompactProductMatrix s m R g)).map f = _
  rw [quaternionicOrdinaryCompactProductMatrix_coordinates, quaternionicOrdinaryCompactProductMatrix_coordinates]
  have hD : (symplecticSignMatrix (Fin s) R).map f = symplecticSignMatrix (Fin s) S := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [symplecticSignMatrix, Matrix.fromBlocks, Matrix.one_apply, hij]
  simp only [pairedCompactBlock, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_mul, line_product_map, hD]
  rfl

end ClassicalFPP.SectionFive
