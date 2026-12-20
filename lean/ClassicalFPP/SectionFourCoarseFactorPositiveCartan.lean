import ClassicalFPP.SectionFourOriginalNativePositiveMatrix
import ClassicalFPP.SectionFourCoarseContentGrading
import ClassicalFPP.SectionFourUnfolding

/-! The inherited regular positive Cartan of the actual coarse unitary factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ)
local notation "m" => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card

/-- Restriction of the original regular vector to the actual selected axes. -/
def contentLocalOriginalPositiveVector : Fin m → ℝ :=
  fun i ↦ originalLowestPositiveVector μ ((contentLocalProductAxes c a ha).symm (.inl i))

theorem contentLocalOriginalPositiveVector_signed_injective (hμ : Antitone μ) :
    Function.Injective (nativeSignedDiagonal
      (fun i ↦ (contentLocalOriginalPositiveVector c a ha μ i : ℂ))) := by
  let f : Fin m → Fin n := fun i ↦ (contentLocalProductAxes c a ha).symm (.inl i)
  have hf : Function.Injective f :=
    (contentLocalProductAxes c a ha).symm.injective.comp Sum.inl_injective
  have he (i : Fin m ⊕ Fin m) :
      nativeSignedDiagonal (fun j ↦ (originalLowestPositiveVector μ j : ℂ))
          (Sum.map f f i) =
        nativeSignedDiagonal (fun j ↦ (contentLocalOriginalPositiveVector c a ha μ j : ℂ)) i := by
    cases i <;> rfl
  intro i j hij
  have h := originalLowestPositiveVector_signed_injective μ hμ
    ((he i).trans (hij.trans (he j).symm))
  cases i <;> cases j <;> simp_all only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq]
  · exact hf h
  · exact hf h

private theorem positive_vector_sign {i : Fin n}
    (hi : Real.sign (signedContent μ i) = 1) :
    Real.sign (originalLowestPositiveVector μ i) = 1 := by
  have hc : signedContent μ i ≠ 0 := by intro hz; simp [hz] at hi
  have hp := Real.sign_mul_pos_of_ne_zero (signedContent μ i) hc
  rw [hi, one_mul] at hp
  have hy : (0 : ℝ) < site μ i := by exact_mod_cast site_pos_of_signedContent_pos μ i hp
  exact Real.sign_of_pos (by
    dsimp [originalLowestPositiveVector]
    linarith [(originalLowestPerturbation_bounds n i).1])

private theorem negative_vector_sign {i : Fin n}
    (hi : Real.sign (signedContent μ i) = -1) :
    Real.sign (originalLowestPositiveVector μ i) = -1 := by
  have hc : signedContent μ i ≠ 0 := by intro hz; simp [hz] at hi
  have hp := Real.sign_mul_pos_of_ne_zero (signedContent μ i) hc
  rw [hi, neg_one_mul] at hp
  have hy : site μ i ≤ -1 := by
    have hneg : signedContent μ i < 0 := by linarith
    have := site_neg_of_signedContent_neg μ i hneg
    omega
  have hyr : (site μ i : ℝ) ≤ -1 := by exact_mod_cast hy
  exact Real.sign_of_neg (by
    dsimp [originalLowestPositiveVector]
    linarith [(originalLowestPerturbation_bounds n i).2])

/-- On the coarse unitary factor the restricted grading is exactly the
sign of its inherited regular vector. -/
theorem coarseContentLocalPositiveVector_sign :
    signContentGrading
      (contentLocalOriginalPositiveVector (signContentGrading (signedContent μ)) 1 zero_lt_one μ) =
    signContentGrading (signedContent μ) ∘
      (contentLocalProductAxes (signContentGrading (signedContent μ)) 1 zero_lt_one).symm ∘
        Sum.inl := by
  funext i
  let j := (contentLocalProductAxes (signContentGrading (signedContent μ)) 1 zero_lt_one).symm
    (.inl i)
  have hj : |signContentGrading (signedContent μ) j| = 1 := by
    dsimp only [j]
    rw [contentLocalProductAxes_inl]
    exact (contentLocalFactorAxes (signContentGrading (signedContent μ)) 1 zero_lt_one i).property
  change Real.sign (originalLowestPositiveVector μ j) =
    signContentGrading (signedContent μ) j
  rcases signContentGrading_values (signedContent μ) j with h | h | h
  · exact (negative_vector_sign μ h).trans h.symm
  · simp [h] at hj
  · exact (positive_vector_sign μ h).trans h.symm

end ClassicalFPP.SectionFour
