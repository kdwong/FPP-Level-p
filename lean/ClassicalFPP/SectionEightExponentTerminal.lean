import ClassicalFPP.SectionEightDeterminantSpectrum

/-! The last simple-coroot inequality directly in the reduced-norm exponents. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionEight
namespace Exponents

variable {I : Type*} {x : I → ℝ} {δ : ℕ} {t : ℝ}

/-- The three possible obstructions at the end of the row arise from
two entries on one plane, entries on different planes, or an entry and
the unpaired axis. -/
def TerminalFailure (x : I → ℝ) (δ : ℕ) (t : ℝ) : Prop :=
  (∀ i, 1/2 < x i) ∧ (∀ i j, i ≠ j → 2 < x i + x j) ∧
    (δ = 1 → ∀ i, 3/2 < x i + |t|)

theorem terminal_iff (hδ : δ ≤ 1) :
    (∀ i j, i ≠ j → 1 < entry x δ t i + entry x δ t j) ↔ TerminalFailure x δ t := by
  constructor
  · intro h
    have hp (i : I) : 1/2 < x i := by
      have hu := h (.inl i) (.inr (.inl i)) (by simp)
      simp only [entry] at hu
      by_contra! hl
      rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hu
      linarith
    refine ⟨hp,?_,?_⟩
    · intro i j hij
      have hu := h (.inr (.inl i)) (.inr (.inl j)) (by simp [hij])
      simp only [entry,abs_of_pos (sub_pos.mpr (hp i)),abs_of_pos (sub_pos.mpr (hp j))] at hu
      linarith
    intro hd i
    have hu := h (.inr (.inl i)) (.inr (.inr ⟨0,by omega⟩)) (by simp)
    simp only [entry,abs_of_pos (sub_pos.mpr (hp i))] at hu
    linarith
  rintro ⟨hp,hs,ht⟩
  have he (i : I) : |x i - 1/2| = x i - 1/2 := abs_of_pos (sub_pos.mpr (hp i))
  have hu (i : I) (_k : Fin δ) : 3/2 < x i + |t| := ht (by have := _k.isLt; omega) i
  rintro (i | i | i) (j | j | j) hij <;> simp only [entry,he]
  · linarith [hp i,hp j]
  · linarith [hp i,hp j]
  · linarith [hu i j]
  · linarith [hp i,hp j]
  · have hd : i ≠ j := fun h ↦ hij (by rw [h])
    linarith [hs i j hd]
  · linarith [hu i j]
  · linarith [hu j i]
  · linarith [hu j i]
  exact (hij (by rw [show i = j from Fin.ext (by omega)])).elim

end Exponents
end ClassicalFPP.SectionEight
