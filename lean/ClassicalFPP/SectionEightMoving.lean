import ClassicalFPP.SectionEightSpectrum
import ClassicalFPP.SectionThreeTerminalCoordinates

/-! The residual set for a decreasing absolute spectrum of type D. -/

noncomputable section
namespace ClassicalFPP.SectionEight
variable {ι : Type*}

/-- Index the entries before sorting, retaining the two positions of every pair. -/
def entry (x : ι → ℝ) (δ : ℕ) (t : ℝ) : ι ⊕ (ι ⊕ Fin δ) → ℝ
  | .inl i => x i + 1/2
  | .inr (.inl i) => |x i - 1/2|
  | .inr (.inr _) => |t|

variable {x : ι → ℝ} {δ : ℕ} {t : ℝ}

theorem entry_range (hδ : δ ≤ 1) (a : ℝ) :
    a ∈ Set.range (entry x δ t) ↔ Spectrum x (δ : ℝ) t a := by
  constructor
  · rintro ⟨i | i | j, rfl⟩
    · exact .inl ⟨i, .inl rfl⟩
    · exact .inl ⟨i, .inr rfl⟩
    · have hd : δ = 1 := by have := j.isLt; omega
      exact .inr ⟨by simp [hd], rfl⟩
  · rintro (⟨i, rfl | rfl⟩ | ⟨hd, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (.inl i), rfl⟩
    · have he : δ = 1 := by exact_mod_cast hd
      exact ⟨.inr (.inr ⟨0, by omega⟩), rfl⟩

/-- A violation of any of the defining type D inequalities determines a
nonempty set of moving planes. Repetition of an absolute value is allowed. -/
theorem exists_moving [Nonempty ι] (hx : ∀ i, 0 ≤ x i) (hδ : δ ≤ 1) (ht : |t| ≤ 1/2)
    {n : ℕ} (e : Fin (n + 2) ≃ ι ⊕ (ι ⊕ Fin δ))
    (a : Fin (n + 2) → ℝ) (ha : Antitone a) (he : ∀ i, entry x δ t (e i) = a i)
    (hout : (∃ i : Fin n, 1 < a i.castSucc.castSucc - a i.castSucc.succ) ∨
      1 < a (Fin.last n).castSucc + a (Fin.last (n + 1))) :
    ∃ S, Moving x (δ : ℝ) t S := by
  rcases hout with ⟨i, hi⟩ | hsum
  · have hs (z) : Spectrum x (δ : ℝ) t z ↔ z ∈ Set.range a := by
      rw [← entry_range hδ, ← e.surjective.range_comp (entry x δ t),
        show entry x δ t ∘ e = a from funext he]
    have hn : 0 ≤ a i.castSucc.succ := by
      rw [← he]
      rcases e i.castSucc.succ with j | j | j
      · exact add_nonneg (hx j) (by norm_num)
      · exact abs_nonneg _
      · exact abs_nonneg _
    refine ⟨_, moving_of_gap hx (by exact_mod_cast hδ) ht hn hi
      ((hs _).mpr ⟨_, rfl⟩) ?_⟩
    intro z hz
    obtain ⟨j, rfl⟩ := (hs z).mp hz
    rcases le_or_gt j i.castSucc.castSucc with hj | hj
    · exact Or.inr (ha hj)
    · exact Or.inl (ha (Fin.castSucc_lt_iff_succ_le.mp hj))
  · have h (u v) (hne : u ≠ v) : 1 < entry x δ t u + entry x δ t v := by
      obtain ⟨i, rfl⟩ := e.surjective u
      obtain ⟨j, rfl⟩ := e.surjective v
      rw [he, he]
      exact hsum.trans_le (SectionThree.two_smallest_sum_le a ha i j
        (fun hij ↦ hne (congrArg e hij)))
    have hd : (δ : ℝ) = 0 ∨ (δ : ℝ) = 1 := by
      rcases show δ = 0 ∨ δ = 1 by omega with h₀ | h₀ <;> simp [h₀]
    refine ⟨_, moving_of_terminal hd ⟨?_, ?_, ?_⟩⟩
    · exact fun i ↦ h (.inl i) (.inr (.inl i)) (by simp)
    · exact fun i j hij ↦ h (.inr (.inl i)) (.inr (.inl j)) (by simp [hij])
    · intro i h₁
      have he₁ : δ = 1 := by exact_mod_cast h₁
      exact h (.inr (.inl i)) (.inr (.inr ⟨0, by omega⟩)) (by simp)

end ClassicalFPP.SectionEight
