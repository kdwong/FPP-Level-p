import ClassicalFPP.SectionSixContentMultiplicity
import ClassicalFPP.SectionSixRetainedCoordinates

/-! Matching the full parameter, including the vanishing split coordinates. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSix

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem count_with_zeros (c t : I → ℝ) (f : ℝ → ℝ → ℕ) :
    (∑ i, f (c i) (t i)) + (∑ i, if t i = 0 then 0 else f (c i) 0) =
      (∑ i, f (c i) 0) + (∑ i, if t i = 0 then 0 else f (c i) (t i)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t i = 0 <;> simp [h, add_comm]

/-- The total multiplicity of each content fixes the number of zero
exponents once the nonzero exponents at that content have been counted. -/
theorem match_exponents (c t : I → ℝ) (d u : J → ℝ)
    (hc : ∀ f : ℝ → ℕ, ∑ i, f (c i) = ∑ j, f (d j))
    (ht : ∀ f : ℝ → ℝ → ℕ, (∀ x, f x 0 = 0) →
      ∑ i, f (c i) (t i) = ∑ j, f (d j) (u j)) :
    ∃ e : I ≃ J, ∀ i, d (e i) = c i ∧ u (e i) = t i := by
  suffices h : ∀ f : ℝ → ℝ → ℕ, ∑ i, f (c i) (t i) = ∑ j, f (d j) (u j) by
    obtain ⟨e, he⟩ := equiv_of_equal_sums (fun i ↦ (c i, t i)) (fun j ↦ (d j, u j))
      (fun f ↦ h (fun x y ↦ f (x, y)))
    exact ⟨e, fun i ↦ Prod.mk.inj (he i)⟩
  intro f
  have h₀ := ht (fun x y ↦ if y = 0 then 0 else f x 0) (by simp)
  have h₁ := ht (fun x y ↦ if y = 0 then 0 else f x y) (by simp)
  have h₂ := hc (fun x ↦ f x 0)
  have h := count_with_zeros c t f
  rw [h₀, h₁, h₂, ← count_with_zeros d u f] at h
  exact Nat.add_right_cancel h

/-- At zero content a sign is immaterial. At positive content the sign
of the difference from the center distinguishes the two plane weights. -/
def splitDifference (c v : ℝ) : ℝ := if c = 0 then |v| else v - c

theorem splitDifference_pos {c v : ℝ} (hc : 0 < c) :
    splitDifference c v = v - c := if_neg hc.ne'

theorem splitDifference_eq_zero {c v : ℝ} (h : splitDifference c v = 0) : v = c := by
  by_cases he : c = 0
  · subst c
    simpa [splitDifference] using h
  exact sub_eq_zero.mp ((show splitDifference c v = v - c from if_neg he).symm.trans h)

namespace IntegralDatum
variable (R : IntegralDatum)

/-- The signed differences from the compact contents. -/
def splitExponent : R.Index → ℝ :=
  Sum.elim R.x (Sum.elim (Sum.elim R.y (-R.y)) (fun _ ↦ 0))

/-- The infinitesimal character comparison on the nonzero split part.
The fixed string is absent from this assertion. -/
def SplitSpectrum (c v : J → ℝ) : Prop :=
  ∀ f : ℝ → ℝ → ℕ, (∀ x, f x 0 = 0) →
    (∑ i, f 0 (R.x i)) + (∑ i, (f (R.center i) (R.y i) + f (R.center i) (-R.y i))) =
      ∑ j, f (c j) (splitDifference (c j) (v j))

variable {R} {c v : J → ℝ}

theorem SplitSpectrum.full (hs : R.SplitSpectrum c v)
    (hc : ∀ f : ℝ → ℕ, ∑ i, f (R.contents i) = ∑ j, f (c j)) :
    ∃ e : R.Index ≃ J, (∀ i, c (e i) = R.contents i) ∧ R.Character (v ∘ e) := by
  have ht (f : ℝ → ℝ → ℕ) (hf : ∀ x, f x 0 = 0) :
      (∑ i, f (R.contents i) (R.splitExponent i)) =
        ∑ j, f (c j) (splitDifference (c j) (v j)) := by
    rw [← hs f hf]
    simp only [Index, contents, splitExponent, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, hf, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
  obtain ⟨e, he⟩ := match_exponents R.contents R.splitExponent c
    (fun j ↦ splitDifference (c j) (v j)) hc ht
  have h (i : R.Index) : splitDifference (R.contents i) (v (e i)) = R.splitExponent i := by
    rw [← (he i).1]
    exact (he i).2
  refine ⟨e, fun i ↦ (he i).1, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [Function.comp_apply, contents, splitExponent, Sum.elim_inl, splitDifference, if_true]
      using h (.inl i)
  · intro i
    have hi : v (e (.inr (.inl (.inl i)))) - R.center i = R.y i := by
      simpa only [contents, splitExponent, Sum.elim_inl, Sum.elim_inr,
        splitDifference_pos (R.center_bounds i).1] using h (.inr (.inl (.inl i)))
    exact sub_eq_iff_eq_add'.mp hi
  · intro i
    have hi : v (e (.inr (.inl (.inr i)))) - R.center i = -R.y i := by
      simpa only [contents, splitExponent, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        splitDifference_pos (R.center_bounds i).1] using h (.inr (.inl (.inr i)))
    rw [sub_eq_add_neg]
    exact sub_eq_iff_eq_add'.mp hi
  · intro j
    exact splitDifference_eq_zero (h (.inr (.inr j)))

end IntegralDatum
end ClassicalFPP.SectionSix
