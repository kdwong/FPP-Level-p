import ClassicalFPP.SplitSymplecticEndRankOneIndex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction

/-!
# The rank-one compact subgroup in special linear coordinates

The reindexing homeomorphism from the original rank-one real symplectic
group to `SL₂(ℝ)` preserves the defining matrix entries. Therefore it
identifies the original compact symplectic subgroup with the orthogonal
subgroup of the special linear group.
-/

noncomputable section
open Matrix Langlands.RealCoveringGroups

set_option autoImplicit false

private def F : (Fin 1 ⊕ Fin 1) ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv := by
    rintro (i | i) <;> fin_cases i <;> simp
  right_inv := by
    intro i
    fin_cases i <;> simp

private theorem homeo_val_reindex (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    (real_symplectic_fin_one_SL2_homeomorph g).val =
      Matrix.reindex F F g.val := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The original rank-one compact symplectic subgroup corresponds exactly
to the orthogonal matrices in the original `SL₂(ℝ)` group. -/
theorem rank_one_symplectic_compact_iff_SL2_orthogonal
    (g : Matrix.symplecticGroup (Fin 1) ℝ) :
    g ∈ symplecticOrthogonalSubgroup (Fin 1) ↔
      (real_symplectic_fin_one_SL2_homeomorph g).val ∈
        Matrix.orthogonalGroup (Fin 2) ℝ := by
  change g.val ∈ Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ↔ _
  rw [homeo_val_reindex]
  simp only [Matrix.mem_orthogonalGroup_iff]
  constructor
  · intro h
    have h' := congrArg (Matrix.reindex F F) h
    change (Matrix.reindexAlgEquiv ℝ ℝ F) (g.val * g.valᵀ) =
      (Matrix.reindexAlgEquiv ℝ ℝ F) (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) at h'
    simpa only [map_mul, Matrix.coe_reindexAlgEquiv,
      Matrix.transpose_reindex, map_one] using h'
  · intro h
    apply (Matrix.reindexAlgEquiv ℝ ℝ F).injective
    change (Matrix.reindexAlgEquiv ℝ ℝ F) (g.val * g.valᵀ) =
      (Matrix.reindexAlgEquiv ℝ ℝ F) (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    simpa only [map_mul, Matrix.coe_reindexAlgEquiv,
      Matrix.transpose_reindex, map_one] using h
