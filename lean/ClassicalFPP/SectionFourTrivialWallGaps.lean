import ClassicalFPP.SectionFourTrivialDirection
import ClassicalFPP.SectionFourDeformation

noncomputable section

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {R l b m : ℕ}

local notation "J" => Lemma47SplitBlock R l b
local notation "line" a:arg => (Sum.inr (Sum.inr a) : J)
local notation "plane" a:arg => (Sum.inl a : J)
local notation "sign" a:arg => (Sum.inr (Sum.inl a) : J)

/-- Translating the original parameter changes exactly the specified
trivial lines and retains the real parts of every other parameter. -/
theorem plateauTrivialLineParameters_re (S : Finset (Fin b)) (t : J → ℂ) (v : ℝ)
    (a : J) :
    (plateauTrivialLineParameters S t v a).re = (t a).re +
      match a with
      | .inr (.inr i) => if i ∈ S then v else 0
      | _ => 0 := by
  rcases a with a | a
  · simp [plateauTrivialLineParameters]
  · rcases a with a | a
    · simp [plateauTrivialLineParameters]
    · by_cases h : a ∈ S <;> simp [plateauTrivialLineParameters, h]

/-- The exact rank-one parameters for the moving trivial lines stay
strictly above the end, plane, and line thresholds throughout the ray. -/
theorem plateauTrivialLine_wall_gaps
    (k : Fin R → ℕ) (S : Finset (Fin b)) (t : J → ℂ) (ℓ h v : ℝ)
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hv : 0 ≤ v) (hm : (m : ℝ) ≤ ℓ)
    (hmoving : ∀ a ∈ S, h ≤ (t (line a)).re)
    (hplane : ∀ a, |(t (plane a)).re| + ((k a : ℝ) - 1) / 2 ≤ ℓ)
    (hsign : ∀ a, |(t (sign a)).re| ≤ ℓ)
    (hfixed : ∀ a ∉ S, |(t (line a)).re| ≤ ℓ) :
    let u := fun a ↦ (plateauTrivialLineParameters S t v a).re
    ∀ a ∈ S,
      ((m : ℝ) + 1 < u (line a)) ∧
      (∀ p, ((k p : ℝ) + 1) / 2 < u (line a) - u (plane p) ∧
        ((k p : ℝ) + 1) / 2 < u (line a) + u (plane p)) ∧
      (∀ p, 1 < u (line a) - u (sign p) ∧ 1 < u (line a) + u (sign p)) ∧
      (∀ c ∉ S, 1 < u (line a) - u (line c) ∧ 1 < u (line a) + u (line c)) ∧
      (∀ c ∈ S, 1 < u (line a) + u (line c)) := by
  intro u a ha
  have hua : u (line a) = (t (line a)).re + v := by
    simp only [u, plateauTrivialLineParameters_re, if_pos ha]
  have hℓ₀ : |(0 : ℝ)| ≤ ℓ := by simpa using hℓ
  have hℓ₁ : |(0 : ℝ)| + (((1 : ℕ) : ℝ) - 1) / 2 ≤ ℓ := by simpa using hℓ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hua]
    exact (moving_trivial_line_bounds hℓ hgap (hmoving a ha) hv hm hℓ₁ hℓ₀).1
  · intro p
    have h := moving_trivial_line_bounds hℓ hgap (hmoving a ha) hv hm (hplane p) hℓ₀
    have hP : u (plane p) = (t (plane p)).re := by
      simp only [u, plateauTrivialLineParameters_re, add_zero]
    rw [hua, hP]
    exact ⟨h.2.1, h.2.2.1⟩
  · intro p
    have h := moving_trivial_line_bounds hℓ hgap (hmoving a ha) hv hm hℓ₁ (hsign p)
    have hP : u (sign p) = (t (sign p)).re := by
      simp only [u, plateauTrivialLineParameters_re, add_zero]
    rw [hua, hP]
    exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  · intro c hc
    have h := moving_trivial_line_bounds hℓ hgap (hmoving a ha) hv hm hℓ₁ (hfixed c hc)
    have hC : u (line c) = (t (line c)).re := by
      simp only [u, plateauTrivialLineParameters_re, if_neg hc, add_zero]
    rw [hua, hC]
    exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  · intro c hc
    have hC : u (line c) = (t (line c)).re + v := by
      simp only [u, plateauTrivialLineParameters_re, if_pos hc]
    rw [hua, hC]
    exact moving_line_sum_gt_one hℓ hgap (hmoving a ha) (hmoving c hc) hv

end ClassicalFPP.SectionFour
