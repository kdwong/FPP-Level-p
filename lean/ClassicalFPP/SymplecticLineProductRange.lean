import ClassicalFPP.SymplecticLineProduct

/-! The independent symplectic line product is exactly the subgroup with linewise matrix support. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace ClassicalFPP

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Every symplectic matrix supported on its labelled quaternionic lines
is the product of its rank-one symplectic line matrices, over every coefficient ring. -/
theorem symplecticLineProduct_surjective_of_support (A : Matrix.symplecticGroup I R)
    (hA : ∀ i j, Sum.elim id id i ≠ Sum.elim id id j → A.val i j = 0) :
    ∃ g : I → Matrix.symplecticGroup (Fin 1) R, symplecticLineProduct I R g = A := by
  let E := Matrix.reindexRingEquiv R (symplecticLineIndices I)
  let M (i : I) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R :=
    fun u v ↦ A.val (symplecticLineIndices I (u, i)) (symplecticLineIndices I (v, i))
  have hm : E (Matrix.blockDiagonal M) = A.val := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [E, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, symplecticLineIndices,
        Matrix.blockDiagonal, M, hA, hij] <;> symm <;> apply hA <;> exact hij
  have ht (B : Matrix ((Fin 1 ⊕ Fin 1) × I) ((Fin 1 ⊕ Fin 1) × I) R) :
      E B.transpose = (E B).transpose := (Matrix.transpose_reindex _ _ _).symm
  have hf : Matrix.blockDiagonal M * Matrix.blockDiagonal (fun _ : I ↦ Matrix.J (Fin 1) R) *
      (Matrix.blockDiagonal M).transpose = Matrix.blockDiagonal (fun _ : I ↦ Matrix.J (Fin 1) R) := by
    apply E.injective
    rw [map_mul, map_mul, ht, hm, symplecticLineIndices_form]
    exact SymplecticGroup.mem_iff.mp A.property
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul] at hf
  have hg := congrArg Matrix.blockDiag hf
  simp only [Matrix.blockDiag_blockDiagonal] at hg
  let g (i : I) : Matrix.symplecticGroup (Fin 1) R :=
    ⟨M i, SymplecticGroup.mem_iff.mpr (congrFun hg i)⟩
  exact ⟨g, Subtype.ext hm⟩

end ClassicalFPP
