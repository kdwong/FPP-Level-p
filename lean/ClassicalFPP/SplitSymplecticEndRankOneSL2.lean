import ClassicalFPP.SplitSymplecticEndFullLieGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import RealCoveringGroup.Groups.Matrix

/-!
# The rank-one real symplectic group and the special linear group

In dimension two, preservation of the standard symplectic form is equivalent
to determinant one. Reindexing the two coordinates identifies the resulting
matrix group, with its inherited topology, with the existing real
special linear group of degree two.
-/

noncomputable section
open Matrix

set_option autoImplicit false

private def e : (Unit ⊕ Unit) ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := fun i => if i = 0 then Sum.inl () else Sum.inr ()
  left_inv := by
    rintro (⟨⟩ | ⟨⟩) <;> simp
  right_inv := by
    intro i
    fin_cases i <;> simp

private theorem det_blocks (A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) :
    A.det = A (Sum.inl ()) (Sum.inl ()) * A (Sum.inr ()) (Sum.inr ()) -
      A (Sum.inl ()) (Sum.inr ()) * A (Sum.inr ()) (Sum.inl ()) := by
  have h := Matrix.det_reindex_self e A
  rw [Matrix.det_fin_two] at h
  simpa [e, Matrix.reindex_apply] using h.symm

private theorem two_by_two_symplectic_identity
    (A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) :
    A * Matrix.J Unit ℝ * Aᵀ = A.det • Matrix.J Unit ℝ := by
  ext i j
  rcases i with (⟨⟩ | ⟨⟩) <;> rcases j with (⟨⟩ | ⟨⟩) <;>
    simp [Matrix.mul_apply, Matrix.J, Matrix.fromBlocks,
      det_blocks, Fintype.sum_sum_type] <;> ring

/-- A two-dimensional real matrix is symplectic exactly when its determinant
is one. -/
theorem rank_one_symplectic_mem_iff_det_one
    (A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) :
    A ∈ Matrix.symplecticGroup Unit ℝ ↔ A.det = 1 := by
  rw [SymplecticGroup.mem_iff, two_by_two_symplectic_identity]
  constructor
  · intro h
    have h' := congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ =>
      M (Sum.inr ()) (Sum.inl ())) h
    simpa [Matrix.J, Matrix.fromBlocks] using h'
  · intro h
    simp [h]

private def sp2_equiv_sl2 : Matrix.symplecticGroup Unit ℝ ≃*
    Matrix.SpecialLinearGroup (Unit ⊕ Unit) ℝ where
  toFun g := ⟨g.val, (rank_one_symplectic_mem_iff_det_one g.val).mp g.property⟩
  invFun g := ⟨g.val, (rank_one_symplectic_mem_iff_det_one g.val).mpr g.property⟩
  left_inv g := by apply Subtype.ext; rfl
  right_inv g := by apply Subtype.ext; rfl
  map_mul' g h := by apply Subtype.ext; rfl

private def sp2_homeo_sl2_block : Matrix.symplecticGroup Unit ℝ ≃ₜ*
    Matrix.SpecialLinearGroup (Unit ⊕ Unit) ℝ where
  toMulEquiv := sp2_equiv_sl2
  continuous_toFun := by
    exact continuous_subtype_val.subtype_mk _
  continuous_invFun := by
    exact continuous_subtype_val.subtype_mk _

private def sl2_reindex : Matrix.SpecialLinearGroup (Unit ⊕ Unit) ℝ ≃*
    Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun g := ⟨Matrix.reindex e e g.val, by simpa [Matrix.det_reindex_self] using g.property⟩
  invFun g := ⟨Matrix.reindex e.symm e.symm g.val,
    by simpa [Matrix.det_reindex_self] using g.property⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  right_inv g := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  map_mul' g h := by
    apply Subtype.ext
    change Matrix.reindex e e (g.val * h.val) =
      Matrix.reindex e e g.val * Matrix.reindex e e h.val
    exact map_mul (Matrix.reindexAlgEquiv ℝ ℝ e) g.val h.val

private theorem continuous_reindex_e :
    Continuous (fun A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ =>
      Matrix.reindex e e A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))

private theorem continuous_reindex_e_symm :
    Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ =>
      Matrix.reindex e.symm e.symm A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (e j)).comp (continuous_apply (e i))

private def sl2_reindex_homeo : Matrix.SpecialLinearGroup (Unit ⊕ Unit) ℝ ≃ₜ*
    Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toMulEquiv := sl2_reindex
  continuous_toFun := by
    exact (continuous_reindex_e.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact (continuous_reindex_e_symm.comp continuous_subtype_val).subtype_mk _

/-- The original rank-one real symplectic matrix group is topologically
isomorphic to the original matrix group `SL₂(ℝ)`. -/
def real_symplectic_rank_one_SL2_homeomorph :
    Matrix.symplecticGroup Unit ℝ ≃ₜ* RealCoveringGroup.RealSL 2 :=
  sp2_homeo_sl2_block.trans sl2_reindex_homeo
