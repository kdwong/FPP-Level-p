import ClassicalFPP.SectionSixColumnDegrees
import ClassicalFPP.SectionSixMovingRay
import ClassicalFPP.SectionFourDeformation

/-! Normalized rank-one transitions for the moving part in Proposition 6.4. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSix.IntegralDatum

/-- The roots with nonconstant parameter, oriented in the positive
direction of the deformation. The Boolean selects a sum or a difference. -/
inductive Wall (R : IntegralDatum) (I : Finset (Fin R.f)) where
  | sum (i j : Fin R.f) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
  | line (i j : Fin R.f) (hi : i ∈ I) (hj : j ∉ I) (plus : Bool)
  | plane (i : Fin R.f) (a : Fin R.r) (hi : i ∈ I) (plus : Bool)
  | sphere (i : Fin R.f) (hi : i ∈ I) (hd : 0 < R.d)

namespace Wall
variable {R : IntegralDatum} {I : Finset (Fin R.f)}

def parameter (t : ℝ) : R.Wall I → ℝ
  | .sum i j _ _ _ => R.lineAt I t i + R.lineAt I t j
  | .line i j _ _ plus => if plus then R.lineAt I t i + R.lineAt I t j
      else R.lineAt I t i - R.lineAt I t j
  | .plane i a _ plus => if plus then R.lineAt I t i + R.y a else R.lineAt I t i - R.y a
  | .sphere i _ _ => R.lineAt I t i

def threshold : R.Wall I → ℝ
  | .sum .. | .line .. => 1
  | .plane _ a _ _ => ((R.l a : ℝ) + 1) / 2
  | .sphere .. => (R.d : ℝ) / 2

theorem threshold_nonneg (w : R.Wall I) : 0 ≤ w.threshold := by
  cases w <;> simp only [threshold] <;> positivity

theorem beyond (w : R.Wall I) (H : R.Admissible I) {t : ℝ} (ht : 0 ≤ t) :
    w.threshold < w.parameter t := by
  cases w with
  | sum i j hi hj hn => exact (H.atTime ht).sum i hi j hj hn
  | line i j hi hj s =>
    cases s
    · exact (H.exchange_lines ht hi hj).1
    exact (H.exchange_lines ht hi hj).2
  | plane i a hi s =>
    cases s
    · exact (H.exchange_planes ht hi a).1
    exact (H.exchange_planes ht hi a).2
  | sphere i hi hd => exact (H.atTime ht).sphere i hi hd

/-- The parity seen by the two-line circle does not change on
complementing all the sign characters. -/
def parity (S : Finset (Fin R.f)) (i : Fin R.f) := if i ∈ S then 1 else 0

theorem parity_complement (S : Finset (Fin R.f)) (i j : Fin R.f) :
    (parity (R := R) Sᶜ i + parity (R := R) Sᶜ j) % 2 =
      (parity (R := R) S i + parity (R := R) S j) % 2 := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [parity, hi, hj]

def pairParity (R : IntegralDatum) (i j : Fin R.f) :=
  (parity (R := R) R.odd i + parity (R := R) R.odd j) % 2

/-- The degree on a real plane is bounded below by the discrete-series
degree. At the sphere end only the large-row vector is acted on. -/
def Contributes (t : ℕ) : R.Wall I → Prop
  | .sum i j _ _ _ | .line i j _ _ _ =>
    Nonempty (R.CircleMonomial Finset.univ t) ∧ t % 2 = pairParity R i j
  | .plane _ a _ _ =>
    Nonempty (R.CircleMonomial (Finset.univ.erase a) t) ∧ R.l a ≤ t
  | .sphere .. => t = 0 ∨ t = 1

def firstDegree : R.Wall I → ℕ
  | .sum i j _ _ _ | .line i j _ _ _ => pairParity R i j
  | .plane _ a _ _ => R.l a
  | .sphere .. => 0

def secondDegree : R.Wall I → ℕ
  | .sum .. | .line .. => 2
  | .plane _ a _ _ => R.l a + 1
  | .sphere .. => 1

theorem degrees {w : R.Wall I} {t : ℕ} (h : w.Contributes t) :
    t = w.firstDegree ∨ (t = w.secondDegree ∧ w.firstDegree ≠ w.secondDegree) := by
  cases w with
  | sum i j _ _ _ | line i j _ _ _ =>
    obtain ⟨⟨M⟩, he⟩ := h
    change t % 2 = pairParity R i j at he
    have hi : pairParity R i j < 2 := Nat.mod_lt _ (by decide)
    have := M.lines
    simp only [firstDegree, secondDegree]
    omega
  | plane _ a _ _ =>
    obtain ⟨⟨M⟩, he⟩ := h
    have ht := M.plane a
    simp only [firstDegree, secondDegree]
    omega
  | sphere i hi hd => simpa [firstDegree, secondDegree, Contributes] using h

/-- The scalar up to a fixed nonzero phase. The normalization on the
sphere gives the negative of the displayed ratio on linear functions. -/
def scalar (w : R.Wall I) (n : ℕ) (z : ℂ) :=
  if n = w.firstDegree then (1 : ℂ) else (z - w.threshold) / (z + w.threshold)

theorem scalar_regular {w : R.Wall I} {n : ℕ} (h : w.Contributes n)
    (H : R.Admissible I) {t : ℝ} (ht : 0 ≤ t) :
    AnalyticAt ℂ (w.scalar n) (w.parameter t : ℂ) ∧ w.scalar n (w.parameter t : ℂ) ≠ 0 := by
  unfold scalar
  rcases degrees h with he | ⟨he, hn⟩
  · simp only [he, if_true]
    exact ⟨analyticAt_const, one_ne_zero⟩
  simp only [he, if_neg hn.symm]
  exact SectionFour.transition_scalar_regular_ne_zero w.threshold_nonneg (w.beyond H ht)

end Wall
end ClassicalFPP.SectionSix.IntegralDatum
