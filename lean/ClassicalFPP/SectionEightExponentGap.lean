import ClassicalFPP.SectionEightExponentTerminal

/-! Adjacent gaps of the reduced-norm exponents and gaps of the
absolute infinitesimal character. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionEight
namespace Exponents

variable {r δ : ℕ} {x : Fin (r+1) → ℝ} {t : ℝ}

/-- Two neighboring planes separated by more than two give a gap of
width greater than one between the inner ends of their two pairs. -/
theorem gap_of_adjacent (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (ht : |t| ≤ 1/2) (i : Fin r) (hi : 2 < x i.castSucc - x i.succ) :
    AbsoluteSpectralGap (Set.range (entry x δ t)) (x i.succ + 1/2) (x i.castSucc - 1/2) := by
  have hpos : 0 < x i.castSucc - 1/2 := by linarith [hn i.succ]
  refine ⟨by linarith [hn i.succ],by linarith,
    ⟨.inr (.inl i.castSucc),?_⟩,?_⟩
  · rw [entry,abs_of_pos hpos]
  rintro _ ⟨j | j | j,rfl⟩ <;> rw [entry]
  · by_cases hj : j ≤ i.castSucc
    · exact Or.inr (by linarith [hx hj])
    have h : i.succ ≤ j := Nat.succ_le_of_lt (show i.val < j.val from lt_of_not_ge hj)
    exact Or.inl (by linarith [hx h])
  · by_cases hj : j ≤ i.castSucc
    · exact Or.inr (by linarith [hx hj,le_abs_self (x j - 1/2)])
    have h : i.succ ≤ j := Nat.succ_le_of_lt (show i.val < j.val from lt_of_not_ge hj)
    exact Or.inl (abs_le.mpr ⟨by linarith [hn j,hn i.succ],by linarith [hx h]⟩)
  exact Or.inl (by linarith [hn i.succ])

/-- If no successive exponent difference exceeds two, a spectral gap
can only lie below every plane. -/
theorem terminal_of_gap (hδ : δ ≤ 1) (hx : Antitone x)
    (hn : ∀ i, 0 ≤ x i) (ht : |t| ≤ 1/2)
    (had : ∀ i : Fin r, x i.castSucc - x i.succ ≤ 2)
    {ℓ h : ℝ} (gap : AbsoluteSpectralGap (Set.range (entry x δ t)) ℓ h) :
    TerminalFailure x δ t := by
  have hm := moving_of_gap hn (by exact_mod_cast hδ : (δ:ℝ) ≤ 1) ht gap.nonneg
    (show 1 < h - ℓ by linarith [gap.width]) ((entry_range hδ h).mp gap.upper_mem)
    (fun c hc ↦ gap.separates c ((entry_range hδ c).mpr hc))
  have hall (i : Fin (r+1)) : h ≤ x i + 1/2 := by
    induction i using Fin.induction with
    | zero =>
      obtain ⟨j,hj⟩ := hm.nonempty
      exact le_trans hj (by linarith [hx (Fin.zero_le j)])
    | succ j hj =>
      by_contra hj'
      exact (had j).not_gt (hm.difference j.castSucc j.succ hj hj')
  have hp (i : Fin (r+1)) : 3/2 < x i := by
    have hu : |x i - 1/2| ≤ ℓ ∨ h ≤ |x i - 1/2| :=
      gap.separates _ ⟨.inr (.inl i),rfl⟩
    have hv := high_pair (x := x) (i := i) gap.nonneg
      (show 1 < h - ℓ by linarith [gap.width]) hu (hall i)
    linarith [gap.width,gap.nonneg]
  exact ⟨fun i ↦ by linarith [hp i],fun i j _ ↦ by linarith [hp i,hp j],
    fun _ i ↦ by linarith [hp i,abs_nonneg t]⟩

end Exponents
end ClassicalFPP.SectionEight
