import AlgebraicFPP.Symplectic.RestoredSymmetry

/-! Restoration of the radical half-sum on nonzero content fibres. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SectionSix.SymmetricDifferences

variable {I J : Type*} [Fintype I] [Fintype J] (c u : I → ℝ)

theorem of_positive_permutations (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x : ℝ, 0 < x → ∀ (n : ℕ) [Nonempty (Fin n)],
      ∀ e : Fin n ≃ {i // c i = x}, ∃ σ : Equiv.Perm (Fin n),
        ∀ i, u (e (σ i)).val = -u (e i).val) :
    SymmetricDifferences c u := by
  let v := fun i ↦ if 0 < c i then u i else 0
  have hv : SymmetricDifferences c v := by
    apply of_fibre_permutations
    intro x n hn e
    by_cases hx : 0 < x
    · obtain ⟨σ,hσ⟩ := h x hx n e
      exact ⟨σ,fun i ↦ by simp only [v,(e i).property,(e (σ i)).property,if_pos hx,hσ]⟩
    exact ⟨Equiv.refl _,fun i ↦ by simp [v,(e i).property,hx]⟩
  intro F hF
  refine Eq.trans ?_ ((hv F hF).trans ?_) <;> apply Finset.sum_congr rfl <;> intro i _
  · rcases (hc i).eq_or_lt with hi|hi
    · simp [← hi,hF]
    · simp [v,hi]
  rcases (hc i).eq_or_lt with hi|hi
  · simp [← hi,hF]
  simp [v,hi]

theorem positive_restored (t r : I → ℂ) (m : ℝ → ℝ)
    (hn : ∀ i, 0 ≤ c i)
    (hc : ∀ i, 0 < c i → (r i).re = c i - m (c i))
    (h : ∀ x : ℝ, 0 < x → ∀ (n : ℕ) [Nonempty (Fin n)],
      ∀ e : Fin n ≃ {i // c i = x}, ∃ σ : Equiv.Perm (Fin n),
        ∀ i, t (e (σ i)).val = 2 * (m x : ℂ) - t (e i).val) :
    SymmetricDifferences c (fun i ↦ (t i + r i).re - c i) := by
  apply of_positive_permutations c _ hn
  intro x hx n hn' e
  obtain ⟨σ,hσ⟩ := h x hx n e
  refine ⟨σ,fun i ↦ ?_⟩
  have he (k : Fin n) : (r (e k).val).re = x - m x := by
    rw [hc _ (by rw [(e k).property]; exact hx),(e k).property]
  simp only [hσ,Complex.add_re,Complex.sub_re,he,(e i).property,(e (σ i)).property,
    two_mul,Complex.ofReal_re]
  ring

theorem extra_zero (h : SymmetricDifferences c u) (v : J → ℝ) :
    SymmetricDifferences (Sum.elim c (fun _ : J ↦ 0)) (Sum.elim u v) := by
  intro F hF
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simpa only [Sum.elim_inl,Sum.elim_inr,hF,Finset.sum_const_zero,add_zero] using h F hF

end ClassicalFPP.SectionSix.SymmetricDifferences
