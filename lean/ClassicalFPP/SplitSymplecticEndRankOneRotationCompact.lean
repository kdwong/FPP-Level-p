import ClassicalFPP.SplitSymplecticEndRankOneCompactSL2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneRotationLift

/-!
# The rotation subgroup of the original rank-one real symplectic group

The standard rotations of `SL₂(ℝ)` are orthogonal.  Under the rank-one
symplectic--special-linear identification, their inverse images therefore
belong to the original compact symplectic subgroup.
-/

noncomputable section
open Matrix Langlands.RealCoveringGroups

set_option autoImplicit false

/-- Every standard special-linear rotation is an orthogonal matrix. -/
theorem sl2Rotation_mem_orthogonalGroup (t : ℝ) :
    (sl2Rotation t).val ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- The standard rotation curve lies in the original rank-one compact
symplectic subgroup after transport from `SL₂(ℝ)`. -/
theorem rank_one_rotation_preimage_mem_compact (t : ℝ) :
    real_symplectic_fin_one_SL2_homeomorph.symm (sl2Rotation t) ∈
      symplecticOrthogonalSubgroup (Fin 1) := by
  rw [rank_one_symplectic_compact_iff_SL2_orthogonal]
  simpa using sl2Rotation_mem_orthogonalGroup t
