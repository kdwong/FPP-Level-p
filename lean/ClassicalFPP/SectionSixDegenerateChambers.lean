import ClassicalFPP.SectionSixRootProjection

/-! The root-free orthogonal chambers in ranks zero and one. -/

noncomputable section
open Module
open scoped Classical BigOperators

namespace ClassicalFPP.SectionSix

theorem orthogonalLongRoots_empty_of_rank_le_one {n : ℕ} (hn : n ≤ 1)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin n) ℝ V) :
    orthogonalPositiveLongRoots e = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro α hα
  obtain ⟨⟨i, ⟨⟨j, hij⟩, s⟩⟩, _, _⟩ := Finset.mem_image.mp hα
  have hi := i.isLt
  have hj := j.isLt
  have hij' : i.val < j.val := hij
  omega

theorem orthogonalShortRoots_empty_rank_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin 0) ℝ V) :
    orthogonalPositiveShortRoots e = ∅ := by
  classical
  simp [orthogonalPositiveShortRoots]

theorem orthogonal_rootProjection_D_rank_le_one {n : ℕ} (hn : n ≤ 1)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin n) ℝ V) (ν : V) :
    IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e) ν ν := by
  rw [orthogonalLongRoots_empty_of_rank_le_one hn]
  constructor
  · simp
  · intro η _
    simp only [sub_self, orthogonalCoordinateNorm, map_zero, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem orthogonal_rootProjection_B_rank_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin 0) ℝ V) (ν : V) :
    IsOrthogonalRootProjection e (orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e)
      ν ν := by
  rw [orthogonalShortRoots_empty_rank_zero, Finset.empty_union]
  exact orthogonal_rootProjection_D_rank_le_one (by omega) e ν

theorem orthogonalLongRho_zero_of_rank_le_one {n : ℕ} (hn : n ≤ 1)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin n) ℝ V) :
    orthogonalLongRho e = 0 := by
  simp only [orthogonalLongRho, orthogonalLongRoots_empty_of_rank_le_one hn,
    Finset.sum_empty, smul_zero]

theorem orthogonalShortLongRho_zero_rank_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin 0) ℝ V) :
    orthogonalShortLongRho e = 0 := by
  simp only [orthogonalShortLongRho, orthogonalShortRoots_empty_rank_zero,
    orthogonalLongRoots_empty_of_rank_le_one (by omega : 0 ≤ 1), Finset.empty_union,
    Finset.sum_empty, smul_zero]

end ClassicalFPP.SectionSix
