import AlgebraicFPP.OrthogonalGradeCentres
import AlgebraicFPP.OrthogonalGradeInterval

/-! Recovery of the two rows of shifted sites from the Levi lowest
weight and the common determinant character. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {a b ε δ p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t
local notation "S₀" => planeSite α β ε δ

namespace PositiveInterval

variable {R : GradedRows α β ε δ t z p q}
  {l : Fin p ↪o Fin a} {l' : Fin q ↪o Fin b}
  (U : PositiveInterval α β ε δ t l l')

/-- The coefficient of the radical half-sum on each selected plane. -/
def halfTrace : ℝ :=
  ((p : ℝ) + q - 1 + ε + δ) / 2 + planesBelow U.x + planesBelow U.y

/-- The unitary labels are those of the selected Levi translated by u. -/
def siteOffset (u : ℝ) : ℝ := 2 * U.halfTrace - t - u

theorem character_offset (u : ℝ) : U.character (U.siteOffset u) = -u := by
  unfold siteOffset halfTrace character intervalTranslation
  ring

private theorem restore_site {x : Fin a → ℝ} (hr : IntervalRow x l) (y : Fin b → ℝ)
    (i : Fin p) (w u : ℝ)
    (hw : w = ((α (l i) : ℝ) + t) - ((δ : ℝ) + 2 * planesBelow y + q) + u) :
    (site α ε (l i) : ℝ) = w + p - 1 - 2 * i.val +
      (2 * (((p : ℝ) + q - 1 + ε + δ) / 2 + planesBelow x + planesBelow y) - t - u) := by
  rw [site,hr.below,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show i.val + 1 ≤ p from i.isLt),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,hw]
  ring

variable (V : PositiveInterval α β ε δ t R.top R.bottom)

theorem spectral_shift (hne : ∃ i, (G₀) i = z) (u : ℝ) :
    R.shift (V.siteOffset u) = u - V.halfTrace := by
  have h := R.shift_add_character V hne (V.siteOffset u)
  rw [V.character_offset] at h
  unfold halfTrace
  linarith only [h]

theorem matches_of_lowest (hα : Antitone α) (hβ : Antitone β)
    (d : UnitaryBlockDatum p q) (u : ℝ)
    (h₁ : ∀ i, d.lowestWeight.top i =
      ((α (R.top i) : ℝ) + t) - ((δ : ℝ) + 2 * planesBelow V.y + q) + u)
    (h₂ : ∀ j, d.lowestWeight.bottom j =
      ((β (R.bottom j) : ℝ) + t) - ((ε : ℝ) + 2 * planesBelow V.x + p) + u) :
    R.Matches d (V.siteOffset u) := by
  constructor
  · intro i
    exact restore_site (ε := ε) (δ := δ) (q := q) (α := α) (t := t) (V.first hα hβ) V.y i _ u (h₁ i)
  intro j
  have hj := restore_site (ε := δ) (δ := ε) (q := p) (α := β) (t := t)
    (V.second hα hβ) V.x j _ u (h₂ j)
  unfold unitaryBottomSite siteOffset halfTrace
  linarith only [hj]

end PositiveInterval
end ClassicalFPP.SectionSix
