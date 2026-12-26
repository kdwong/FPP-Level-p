import ClassicalFPP.SectionSixNativeViolation

/-! The moving set in the integral orthogonal case. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionSix.IntegralDatum

variable {I : Type*} [Fintype I] {c v : I → ℝ} {D : IntegralDatum}

/-- If the entire Cartan has positive content and positive shifted
coordinates, an upper interval may be chosen to be the entire Cartan. -/
theorem separated_of_positive [Nonempty I] (hc : ∀ i, 0 < c i) (hv : ∀ i, 0 < v i) :
    Separated c v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  exact ⟨c i, v j, 0, hc i, le_rfl, hv j, ⟨i, le_rfl⟩,
    fun k _ ↦ hj k (Finset.mem_univ k), fun k hk ↦ (hk.not_ge (hi k (Finset.mem_univ k))).elim⟩

/-- These are the three consequences of the unitary estimates needed
for the spectral argument, before a gap or a terminal root is chosen. -/
structure PositiveEstimates (d : ℕ) (c v : I → ℝ) : Prop where
  ordinary : ∀ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h → PositiveBounds c v ℓ h
  half : d % 2 = 1 → (∀ i, 1 / 2 < |v i|) → ∀ i, c i ≠ 1 / 2
  steps : (∀ i, 0 < c i) → (d % 2 = 1 → ∀ i, c i ≠ 1 / 2) → UnitSteps v

theorem InCoordinates.moving [Nonempty I] (hc : D.InCoordinates c v)
    (hz : D.SplitZero) (out : Violation D.d v)
    (est : PositiveEstimates D.d c v) (hn : ¬ Separated c v) :
    ∃ S, D.Admissible S := by
  rcases hc.alternatives hz out est.ordinary est.half est.steps with h | ⟨h, h'⟩ | h
  · exact (hn h).elim
  · exact (hn (separated_of_positive h h')).elim
  exact h

omit [Fintype I] in
/-- At zero content the unitary assertions are vacuous. -/
theorem positiveEstimates_zero [Nonempty I] (d : ℕ) (v : I → ℝ) :
    PositiveEstimates d (fun _ ↦ 0) v := by
  exact ⟨fun _ _ _ _ h ↦ (lt_irrefl _ h).elim, fun _ _ _ ↦ by norm_num,
    fun h _ ↦ (lt_irrefl _ (h (Classical.arbitrary I))).elim⟩

theorem InCoordinates.moving_zero [Nonempty I] (hc : D.InCoordinates (fun _ ↦ 0) v)
    (hz : D.SplitZero) (out : Violation D.d v) :
    ∃ S, D.Admissible S := by
  apply hc.moving hz out (positiveEstimates_zero D.d v)
  rintro ⟨_, _, _, ht, _, _, ⟨_, hi⟩, _⟩
  exact ht.not_ge hi

end ClassicalFPP.SectionSix.IntegralDatum
