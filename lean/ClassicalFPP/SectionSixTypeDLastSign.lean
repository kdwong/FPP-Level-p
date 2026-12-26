import ClassicalFPP.SectionSixSignedWeightCoordinates

/-! Invariance of the positive type-D roots under the final coordinate sign. -/

noncomputable section
open Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem orthogonalPositiveLongRoots_subset_of_last_sign
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e e' : Basis (Fin (n + 1)) ℝ V)
    (hp : ∀ i, i ≠ Fin.last n → e' i = e i)
    (hlast : e' (Fin.last n) = e (Fin.last n) ∨ e' (Fin.last n) = -e (Fin.last n)) :
    orthogonalPositiveLongRoots e' ⊆ orthogonalPositiveLongRoots e := by
  intro ν hν
  obtain ⟨⟨i, ⟨j, hij⟩, b⟩, _, rfl⟩ := Finset.mem_image.mp hν
  have hi : i ≠ Fin.last n := ne_of_lt (hij.trans_le (Fin.le_last j))
  by_cases hj : j = Fin.last n
  · subst j
    rcases hlast with he | he
    · exact Finset.mem_image.mpr ⟨⟨i, ⟨Fin.last n, hij⟩, b⟩, Finset.mem_univ _, by
        simp only [orthogonalPositiveLongRoot, hp i hi, he]⟩
    · refine Finset.mem_image.mpr ⟨⟨i, ⟨Fin.last n, hij⟩, !b⟩, Finset.mem_univ _, ?_⟩
      cases b <;> simp [orthogonalPositiveLongRoot, orthogonalRootSign, hp i hi, he]
  · exact Finset.mem_image.mpr ⟨⟨i, ⟨j, hij⟩, b⟩, Finset.mem_univ _, by
      simp only [orthogonalPositiveLongRoot, hp i hi, hp j hj]⟩

theorem orthogonalPositiveLongRoots_eq_of_last_sign
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e e' : Basis (Fin (n + 1)) ℝ V)
    (hp : ∀ i, i ≠ Fin.last n → e' i = e i)
    (hlast : e' (Fin.last n) = e (Fin.last n) ∨ e' (Fin.last n) = -e (Fin.last n)) :
    orthogonalPositiveLongRoots e' = orthogonalPositiveLongRoots e := by
  apply Finset.Subset.antisymm (orthogonalPositiveLongRoots_subset_of_last_sign e e' hp hlast)
  apply orthogonalPositiveLongRoots_subset_of_last_sign e' e (fun i hi ↦ (hp i hi).symm)
  rcases hlast with he | he
  · exact Or.inl he.symm
  · exact Or.inr (by rw [he, neg_neg])

theorem coordinateVector_long_rho {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) :
    e.equivFun.symm (fun i ↦ ((n - (i.val + 1) : ℕ) : ℝ)) = orthogonalLongRho e := by
  apply e.equivFun.injective
  funext i
  rw [LinearEquiv.apply_symm_apply, orthogonalLongRho_coordinates]

theorem exists_signed_coordinates_nonnegative_last {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin (n + 1) ≃ I) (s : I → Bool) :
    ∃ s' : I → Bool, s' (f (Fin.last n)) = false ∧
      orthogonalPositiveLongRoots (signedRealCoordinateBasis f s') =
        orthogonalPositiveLongRoots (signedRealCoordinateBasis f s) ∧
      orthogonalLongRho (signedRealCoordinateBasis f s') = orthogonalLongRho (signedRealCoordinateBasis f s) := by
  let s' := Function.update s (f (Fin.last n)) false
  have hp (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
      signedRealCoordinateBasis f s' i = signedRealCoordinateBasis f s i := by
    have hf : f i ≠ f (Fin.last n) := fun h ↦ hi (f.injective h)
    simp [signedRealCoordinateBasis_apply, s', hf, hf.symm]
  have hl : signedRealCoordinateBasis f s' (Fin.last n) = signedRealCoordinateBasis f s (Fin.last n) ∨
      signedRealCoordinateBasis f s' (Fin.last n) = -signedRealCoordinateBasis f s (Fin.last n) := by
    cases hs : s (f (Fin.last n))
    · exact Or.inl (by simp [signedRealCoordinateBasis_apply, s', hs])
    · exact Or.inr (by simp [signedRealCoordinateBasis_apply, s', hs])
  have hr := orthogonalPositiveLongRoots_eq_of_last_sign
    (signedRealCoordinateBasis f s) (signedRealCoordinateBasis f s') hp hl
  refine ⟨s', by simp [s'], hr, ?_⟩
  simp only [orthogonalLongRho, hr]

end ClassicalFPP.SectionSix
