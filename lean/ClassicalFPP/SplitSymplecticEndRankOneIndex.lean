import ClassicalFPP.SplitSymplecticEndRankOneSL2

/-!
# The original rank-one symplectic index

Reindexing the one-dimensional symplectic coordinate from `Fin 1` to `Unit`
preserves the standard symplectic form and the matrix group topology. The
result identifies the original rank-one matrix group used by the real-line
parabolic with the existing real special linear group.
-/

noncomputable section
open Matrix

set_option autoImplicit false

private def e₁ : Fin 1 ≃ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv i := by cases i; rfl

private def E : (Fin 1 ⊕ Fin 1) ≃ (Unit ⊕ Unit) := e₁.sumCongr e₁

private theorem reindex_J :
    Matrix.reindex E E (Matrix.J (Fin 1) ℝ) = Matrix.J Unit ℝ := by
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j) <;>
    fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.J, Matrix.fromBlocks, E, e₁]

private theorem reindex_fin_one_symplectic_iff
    (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    A ∈ Matrix.symplecticGroup (Fin 1) ℝ ↔
      Matrix.reindex E E A ∈ Matrix.symplecticGroup Unit ℝ := by
  simp only [SymplecticGroup.mem_iff]
  constructor
  · intro h
    have h' := congrArg (Matrix.reindex E E) h
    change (Matrix.reindexAlgEquiv ℝ ℝ E) (A * Matrix.J (Fin 1) ℝ * Aᵀ) =
      Matrix.reindex E E (Matrix.J (Fin 1) ℝ) at h'
    simpa only [map_mul, Matrix.coe_reindexAlgEquiv,
      Matrix.transpose_reindex, reindex_J] using h'
  · intro h
    apply (Matrix.reindexAlgEquiv ℝ ℝ E).injective
    change (Matrix.reindexAlgEquiv ℝ ℝ E) (A * Matrix.J (Fin 1) ℝ * Aᵀ) =
      Matrix.reindex E E (Matrix.J (Fin 1) ℝ)
    simpa only [map_mul, Matrix.coe_reindexAlgEquiv,
      Matrix.transpose_reindex, reindex_J] using h

private def fin_one_sp_unit_equiv : Matrix.symplecticGroup (Fin 1) ℝ ≃*
    Matrix.symplecticGroup Unit ℝ where
  toFun g := ⟨Matrix.reindex E E g.val,
    (reindex_fin_one_symplectic_iff g.val).mp g.property⟩
  invFun g := ⟨Matrix.reindex E.symm E.symm g.val, by
    apply (reindex_fin_one_symplectic_iff _).mpr
    simpa [Matrix.reindex_apply] using g.property⟩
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
    change Matrix.reindex E E (g.val * h.val) =
      Matrix.reindex E E g.val * Matrix.reindex E E h.val
    exact map_mul (Matrix.reindexAlgEquiv ℝ ℝ E) g.val h.val

private theorem continuous_reindex_E :
    Continuous (fun A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ =>
      Matrix.reindex E E A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (E.symm j)).comp (continuous_apply (E.symm i))

private theorem continuous_reindex_E_symm :
    Continuous (fun A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ =>
      Matrix.reindex E.symm E.symm A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (E j)).comp (continuous_apply (E i))

private def fin_one_sp_unit_homeo : Matrix.symplecticGroup (Fin 1) ℝ ≃ₜ*
    Matrix.symplecticGroup Unit ℝ where
  toMulEquiv := fin_one_sp_unit_equiv
  continuous_toFun := by
    exact (continuous_reindex_E.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact (continuous_reindex_E_symm.comp continuous_subtype_val).subtype_mk _

/-- The original rank-one real symplectic matrix group is topologically
isomorphic to the original real special linear matrix group. -/
def real_symplectic_fin_one_SL2_homeomorph : Matrix.symplecticGroup (Fin 1) ℝ ≃ₜ*
    RealCoveringGroup.RealSL 2 :=
  fin_one_sp_unit_homeo.trans real_symplectic_rank_one_SL2_homeomorph
