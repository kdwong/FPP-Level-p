import ClassicalFPP.SectionFourPlateauLevi
import AlgebraicFPP.Symplectic.SplitRetainedRow

/-! Choice of a plateau cut, distinguishing equality with the central cut. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionFour

theorem plateauCut_half : plateauCutValue (1/2) = centralContentValue := by
  funext x
  by_cases hx : centralContentValue x = 0
  · simp [plateauCutValue,exteriorGrade,hx]
  · exact if_neg (not_le.mpr (centralContentValue_exterior x hx))

/-- If the plateau contains no new noncentral axis, the threshold
may be chosen to be one half. Otherwise its inner central grading
defines a proper parabolic of the retained symplectic group. -/
theorem exists_plateau_cut_with_inner {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) :
    ∃ a : ℝ, 0 ≤ a ∧
      (∀ i, plateauCutValue a (signedContent μ i) = 0 ↔
        (site μ i).natAbs ≤ centralRank μ + 2 * p + 1) ∧
      (plateauCutValue a = centralContentValue ∨
        centralContentValue ∘ signedContent (retainedRow μ (plateauCutValue a)) ≠ 0) := by
  obtain ⟨a,ha,hcut⟩ := exists_plateau_content_cut μ hμ hp
  by_cases hu : centralContentValue ∘ signedContent (retainedRow μ (plateauCutValue a)) = 0
  · refine ⟨1/2,by norm_num,?_,Or.inl plateauCut_half⟩
    intro i
    rw [plateauCut_half,← hcut i]
    constructor
    · intro h
      simp [plateauCutValue,h,exteriorGrade]
    · intro h
      let c := plateauCutValue a ∘ signedContent μ
      have hi : i ∈ (contentLevelIndexSet c 0).val :=
        Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      rw [← level_zero_enumeration] at hi
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
      have hj := congrFun hu j
      rw [Function.comp_apply,retainedRow_content μ (plateauCutValue a) hμ
        (plateauCutValue_monotone a) (plateauCutValue_odd a ha)] at hj
      exact hj
  · exact ⟨a,ha,hcut,Or.inr hu⟩

end ClassicalFPP.SectionFour
