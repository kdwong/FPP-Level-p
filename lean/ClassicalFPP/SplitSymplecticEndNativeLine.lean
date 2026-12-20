import ClassicalFPP.SplitSymplecticEndOriginalCompact

/-! The compact parabolic intersection in the original real matrix indexing. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable {I K : Type*} [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K]

theorem reindex_active_scalar_iff (e : I ≃ K) (A : Matrix I I ℂ)
    (i : I) (a : ℂ) :
    Matrix.reindex e e A *ᵥ Pi.single (e i) (1 : ℂ) =
        a • Pi.single (e i) (1 : ℂ) ↔
      A *ᵥ Pi.single i (1 : ℂ) = a • Pi.single i (1 : ℂ) := by
  constructor
  · intro h
    rw [Matrix.mulVec_single_one] at h ⊢
    funext j
    have hj := congrFun h (e j)
    simpa [Matrix.reindex_apply, Pi.single_apply, Pi.smul_apply,
      e.injective.eq_iff] using hj
  · intro h
    rw [Matrix.mulVec_single_one] at h ⊢
    funext j
    have hj := congrFun h (e.symm j)
    simpa [Matrix.reindex_apply, Pi.single_apply, Pi.smul_apply,
      e.symm_apply_eq] using hj

theorem real_active_line_iff_complex_general (A : Matrix I I ℂ) (i : I) (a : ℝ) :
    complexMatrixRealification A *ᵥ Pi.single (Sum.inl i) (1 : ℝ) =
        a • Pi.single (Sum.inl i) (1 : ℝ) ↔
      A *ᵥ Pi.single i (1 : ℂ) =
        (a : ℂ) • Pi.single i (1 : ℂ) := by
  constructor
  · intro h
    rw [Matrix.mulVec_single_one] at h ⊢
    funext j
    apply Complex.ext
    · have hj := congrFun h (Sum.inl j)
      by_cases hj0 : j = i
      all_goals simpa [hj0, complexMatrixRealification, Matrix.col_apply,
        Matrix.fromBlocks, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hj
    · have hj := congrFun h (Sum.inr j)
      by_cases hj0 : j = i
      all_goals simpa [hj0, complexMatrixRealification, Matrix.col_apply,
        Matrix.fromBlocks, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hj
  · intro h
    rw [Matrix.mulVec_single_one] at h ⊢
    funext j
    cases j with
    | inl k =>
        have hk := congrFun h k
        have hr := congrArg Complex.re hk
        by_cases hk0 : k = i
        all_goals simpa [hk0, complexMatrixRealification, Matrix.col_apply,
          Matrix.fromBlocks, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hr
    | inr k =>
        have hk := congrFun h k
        have hi := congrArg Complex.im hk
        by_cases hk0 : k = i
        all_goals simpa [hk0, complexMatrixRealification, Matrix.col_apply,
          Matrix.fromBlocks, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hi

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem native_real_active_line_iff
    (U : Matrix.unitaryGroup (Unit ⊕ J) ℂ) (a : ℝ) :
    (endActualRealCompactHomeomorph U).val.val *ᵥ
        Pi.single (Sum.inl ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ()))) (1 : ℝ) =
      a • Pi.single (Sum.inl ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ()))) (1 : ℝ) ↔
    complexMatrixRealification U.val *ᵥ
        Pi.single (Sum.inl (Sum.inl ())) (1 : ℝ) =
      a • Pi.single (Sum.inl (Sum.inl ())) (1 : ℝ) := by
  let e : Unit ⊕ J ≃ Fin (Fintype.card (Unit ⊕ J)) :=
    Fintype.equivFin (Unit ⊕ J)
  change complexMatrixRealification (Matrix.reindex e e U.val) *ᵥ
      Pi.single (Sum.inl (e (Sum.inl ()))) (1 : ℝ) =
        a • Pi.single (Sum.inl (e (Sum.inl ()))) (1 : ℝ) ↔ _
  exact ((real_active_line_iff_complex_general
    (Matrix.reindex e e U.val) (e (Sum.inl ())) a).trans
      (reindex_active_scalar_iff e U.val (Sum.inl ()) (a : ℂ))).trans
        (real_active_line_iff_complex_general U.val (Sum.inl ()) a).symm

/-- The image of the compact product in the original real symplectic compact
group is precisely the stabilizer of the active real coordinate line. -/
theorem actual_compact_intersection_native_range :
    Set.range (endActualCompactIntersectionInclusion (J := J)) =
      {g : symplecticOrthogonalSubgroup (Fin (Fintype.card (Unit ⊕ J))) |
        ∃ a : ℝ, g.val.val *ᵥ
            Pi.single (Sum.inl ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ()))) (1 : ℝ) =
          a • Pi.single (Sum.inl ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ()))) (1 : ℝ)} := by
  rw [endActualCompactIntersection_range]
  ext g
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hn := (native_real_active_line_iff
      (endActualRealCompactHomeomorph.symm g) a).mpr ha
    simpa only [ContinuousMulEquiv.apply_symm_apply] using hn
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply (native_real_active_line_iff
      (endActualRealCompactHomeomorph.symm g) a).mp
    simpa only [ContinuousMulEquiv.apply_symm_apply] using ha

end ClassicalFPP.SplitSymplecticEnd
