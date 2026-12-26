import ClassicalFPP.SectionSevenComparison
import ClassicalFPP.SectionSevenMinimal

/-! Local operators in the minimal principal series. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

/-- The two doubled spin weights and the vector weight on the
simultaneous circle. The vector weight may also be zero on the source. -/
def LineWeight (n : ℤ) : Prop :=
  ∃ p q r : ℤ, |p| = 1 ∧ |q| = 1 ∧ |r| ≤ 1 ∧ 2 * n = p + 2 * r + q

theorem line_weight_integral {p q r : ℤ} (hp : |p| = 1) (hq : |q| = 1) (hr : |r| ≤ 1) :
    ∃ n : ℤ, LineWeight n ∧ 2 * n = p + 2 * r + q := by
  have h : 2 * ((p + 2 * r + q) / 2) = p + 2 * r + q := by
    simp only [abs_eq_max_neg] at hp hq
    omega
  exact ⟨_, ⟨p, q, r, hp, hq, hr, h⟩, h⟩

theorem LineWeight.bound {n : ℤ} (h : LineWeight n) : |n| ≤ 2 := by
  obtain ⟨p, q, r, hp, hq, hr, he⟩ := h
  simp only [abs_eq_max_neg] at *
  omega

namespace LocalOperator

/-- Comparisons with the two possible initial circle characters. For
a negative target weight the opposite orientation is understood. -/
def LineCircle (D : LocalOperator) : Prop :=
  ∃ n : ℤ, LineWeight n ∧ (n = 0 → D.Normalized) ∧
    (|n| = 1 → D.Normalized ∨ D.Circle (-1)) ∧ (|n| = 2 → D.Circle 0)

theorem LineCircle.regular {D : LocalOperator} (C : D.LineCircle) {u : ℝ}
    (hu : 1 < u) : D.Regular u := by
  obtain ⟨n, hn, h₀, h₁, h₂⟩ := C
  have := hn.bound
  have hc : n = 0 ∨ |n| = 1 ∨ |n| = 2 := by
    simp only [abs_eq_max_neg] at *
    omega
  rcases hc with h | h | h
  · exact (h₀ h).regular u
  · rcases h₁ h with hm | hm
    · exact hm.regular u
    exact hm.transition.regular (by norm_num) (by norm_num; linarith)
  exact (h₂ h).transition.regular (by norm_num) (by simpa using hu)

end LocalOperator

variable {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)} {v : ℝ}

/-- The varying roots of the minimal deformation. Differences on
the moving Levi are excluded, since the parameter there is central. -/
inductive LineFactor (d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c)) (v : ℝ)
    (D : LocalOperator) : ℝ → Prop
  | mixed {i j : Fin c} (hi : i ∈ I) (hj : j ∉ I)
      (hc : D.LineCircle) {u : ℝ} (hu : u = move I x v i - move I x v j ∨
        u = move I x v i + move I x v j) : LineFactor d x I v D u
  | sum {i j : Fin c} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
      (hc : D.LineCircle) : LineFactor d x I v D (move I x v i + move I x v j)
  | short {i : Fin c} (hi : i ∈ I) (hd : 0 < d)
      (hc : D.Normalized ∨ Nonempty D.LineEnd ∨ D.Circle (-1)) :
      LineFactor d x I v D (move I x v i)

theorem LineFactor.regular (M : LineMotion d x I) (hv : 0 ≤ v)
    {D : LocalOperator} {u : ℝ} (F : LineFactor d x I v D u) : D.Regular u := by
  cases F with
  | mixed hi hj hc hu =>
    rcases hu with rfl | rfl
    · exact hc.regular (M.bounds hv hi hj).1
    exact hc.regular (M.bounds hv hi hj).2
  | sum hi hj hij hc => exact hc.regular (M.moving_sum hv hi hj hij)
  | short hi hd hc =>
    have hp := M.end_positive hv hi hd
    rcases hc with h | h | h
    · exact h.regular _
    · exact (Classical.choice h).transition.regular le_rfl hp
    exact h.transition.regular (by norm_num) (by simpa using hp)

end ClassicalFPP.SectionSeven
