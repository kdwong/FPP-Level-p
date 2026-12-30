import ClassicalFPP.SectionEightSeparation

/-! The numerical residual spectrum in Lemma 8.1, with all multiplicities retained. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 470000
namespace ClassicalFPP.SectionEight
open SectionSix.IntegralDatum
variable {r δ : ℕ} {x : Fin (r+1) → ℝ} {t : ℤ}

/-- The type D inequalities fail if two successive absolute coordinates
have a gap exceeding one, or if the two least absolute coordinates have
sum exceeding one. The two coordinates in the sum have distinct indices,
even when their values agree. -/
def OutsideDeterminantSpectrum (x : Fin (r+1) → ℝ) (δ : ℕ) (t : ℤ) : Prop :=
  (∃ ℓ h, AbsoluteSpectralGap (Set.range (entry x δ ((t:ℝ)/2))) ℓ h) ∨
    ∀ i j, i ≠ j → 1 < entry x δ ((t:ℝ)/2) i + entry x δ ((t:ℝ)/2) j

theorem OutsideDeterminantSpectrum.moving
    (h : OutsideDeterminantSpectrum x δ t) (hδ : δ ≤ 1)
    (ht : -1 ≤ t ∧ t ≤ 1) (hn : ∀ i, 0 ≤ x i) :
    ∃ I, Moving x (δ:ℝ) ((t:ℝ)/2) I := by
  rcases h with ⟨a,b,hgap⟩ | hsum
  · have ht' : (-1:ℝ) ≤ t ∧ (t:ℝ) ≤ 1 := by exact_mod_cast ht
    have hu : |(t:ℝ)/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    exact ⟨_,moving_of_gap hn (by exact_mod_cast hδ) hu hgap.nonneg
      (by linarith [hgap.width] : 1 < b - a) ((entry_range hδ b).mp hgap.upper_mem)
      (fun c hc ↦ hgap.separates c ((entry_range hδ c).mpr hc))⟩
  have hδ' : (δ:ℝ) = 0 ∨ (δ:ℝ) = 1 := by
    exact_mod_cast (show δ = 0 ∨ δ = 1 by omega)
  refine ⟨_,moving_of_terminal hδ' ⟨?_,?_,?_⟩⟩
  · exact fun i ↦ hsum (.inl i) (.inr (.inl i)) (by simp)
  · exact fun i j hij ↦ hsum (.inr (.inl i)) (.inr (.inl j)) (by simp [hij])
  intro i hd
  have h₁ : δ = 1 := by exact_mod_cast hd
  exact hsum (.inr (.inl i)) (.inr (.inr ⟨0,by omega⟩)) (by simp)

end ClassicalFPP.SectionEight
