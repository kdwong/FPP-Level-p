import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagMotion

/-! A single zero coordinate suffices throughout the split deformation. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 310000


namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven SectionSeven.SignedOrder
variable {R : IntegralDatum}

/-- In equal odd dimensions the least grading value belongs to a
zero exponent which is fixed by every admissible deformation. -/
theorem terminal_zero (a : Grade R.blockNumber)
    (ho : ∀ i j, R.exponents i < R.exponents j → a.val i < a.val j)
    (hd : R.d = 0) (hc : R.c % 2 = 1)
    (ha : ∃ I, R.Admissible I) :
    ∃ k : Fin R.blockNumber, (∀ i, a.val k ≤ a.val i) ∧ R.exponents k = 0 ∧
      ∀ I, R.Admissible I → k ∉ R.movingBlocks I := by
  obtain ⟨I,hI⟩ := ha
  obtain ⟨i,_,hi⟩ := hI.fixed_zero hd hc
  have hu : (Finset.univ : Finset (Fin R.blockNumber)).Nonempty :=
    ⟨R.slot (.inl i), Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image _ a.val hu
  have hm (j) : a.val k ≤ a.val j := hk j (Finset.mem_univ _)
  have he : R.exponents k = 0 := by
    refine le_antisymm (le_of_not_gt fun hp ↦ ?_) ?_
    · exact (hm (R.slot (.inl i))).not_gt (ho _ _ (by rw [exponents_line,hi]; exact hp))
    · obtain ⟨j|j,rfl⟩ := R.slot.surjective k
      · rw [exponents_line]; exact R.line_nonneg _
      rw [exponents_plane]; exact R.plane_nonneg _
  refine ⟨k,hm,he,?_⟩
  intro J hJ hm'
  obtain ⟨j,hj,rfl⟩ := moving_iff.mp hm'
  obtain ⟨i',hi',hx⟩ := hJ.fixed_zero hd hc
  have hgap := hJ.line j hj i' hi'
  rw [exponents_line] at he
  linarith

#print axioms terminal_zero
end ClassicalFPP.SectionSix.IntegralDatum
