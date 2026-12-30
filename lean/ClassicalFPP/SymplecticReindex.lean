import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic

/-! Relabelling symplectic coordinates, with the compact unitary condition preserved. -/

noncomputable section
open Matrix

namespace ClassicalFPP

variable {I J S : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing S]

def symplecticCoordinateReindex (e : I ≃ J) :
    Matrix (I ⊕ I) (I ⊕ I) S ≃ₐ[S] Matrix (J ⊕ J) (J ⊕ J) S :=
  Matrix.reindexAlgEquiv S S (Equiv.sumCongr e e)

theorem symplecticCoordinateReindex_J (e : I ≃ J) :
    symplecticCoordinateReindex (S := S) e (Matrix.J I S) = Matrix.J J S := by
  ext (i | i) (j | j) <;>
    simp [symplecticCoordinateReindex, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

theorem symplecticCoordinateReindex_mem_iff (e : I ≃ J)
    (M : Matrix (I ⊕ I) (I ⊕ I) S) :
    symplecticCoordinateReindex e M ∈ Matrix.symplecticGroup J S ↔
      M ∈ Matrix.symplecticGroup I S := by
  let F := symplecticCoordinateReindex (S := S) e
  have ht (X : Matrix (I ⊕ I) (I ⊕ I) S) : F X.transpose = (F X).transpose := rfl
  have hJ : F (Matrix.J I S) = Matrix.J J S := symplecticCoordinateReindex_J e
  simp only [SymplecticGroup.mem_iff']
  change (F M).transpose * Matrix.J J S * F M = Matrix.J J S ↔ _
  rw [← hJ, ← ht, ← map_mul, ← map_mul, F.injective.eq_iff]

/-- An equivalence of coordinate labels induces an equivalence of the
corresponding symplectic groups. -/
def symplecticReindex (e : I ≃ J) : Matrix.symplecticGroup I S ≃* Matrix.symplecticGroup J S where
  toFun g := ⟨symplecticCoordinateReindex e g.val,
    (symplecticCoordinateReindex_mem_iff e g.val).mpr g.property⟩
  invFun g := ⟨symplecticCoordinateReindex e.symm g.val,
    (symplecticCoordinateReindex_mem_iff e.symm g.val).mpr g.property⟩
  left_inv g := by
    apply Subtype.ext
    change (symplecticCoordinateReindex e).symm (symplecticCoordinateReindex e g.val) = g.val
    exact (symplecticCoordinateReindex e).symm_apply_apply _
  right_inv g := by
    apply Subtype.ext
    change symplecticCoordinateReindex e ((symplecticCoordinateReindex e).symm g.val) = g.val
    exact (symplecticCoordinateReindex e).apply_symm_apply _
  map_mul' g h := Subtype.ext (map_mul (symplecticCoordinateReindex e) g.val h.val)

theorem symplecticReindex_unitary (e : I ≃ J) (g : Matrix.symplecticGroup I ℂ)
    (hg : g.val ∈ Matrix.unitaryGroup (I ⊕ I) ℂ) :
    (symplecticReindex e g).val ∈ Matrix.unitaryGroup (J ⊕ J) ℂ := by
  let F := symplecticCoordinateReindex (S := ℂ) e
  have ht (M : Matrix (I ⊕ I) (I ⊕ I) ℂ) : F M.conjTranspose = (F M).conjTranspose := rfl
  have hunitary : g.val.conjTranspose * g.val = 1 := Matrix.mem_unitaryGroup_iff'.mp hg
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (F g.val).conjTranspose * F g.val = 1
  rw [← ht, ← map_mul, hunitary, map_one]

end ClassicalFPP
