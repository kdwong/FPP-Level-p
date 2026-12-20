import ClassicalFPP.SectionFourTrivialDescendingWallSequence
import ClassicalFPP.SectionFourTrivialWallGaps

noncomputable section

open scoped Classical

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- The determinant parameter on a signed fine fibre. The symplectic
residual fibre has zero determinant parameter. -/
def WallGradeLabel.parameter {J : Type*} (t : J → ℂ) : WallGradeLabel J → ℂ
  | .zero => 0
  | .positive j => t j
  | .negative j => -t j

namespace ComplementaryRootSignature

/-- The active parameter in wall coordinates for the full relative
parabolic. For an end it is the line parameter and for an exchange it
is the signed difference of the two block parameters. -/
def activeParameter {J : Type*} (t : J → ℂ) : ComplementaryRootSignature J → ℂ
  | .end p => t p
  | .difference p q => t p - t q
  | .sumFixed p q | .sumMoving p q => t p + t q

/-- For an exchange, the signed difference in the descending
source parabolic is the active parameter. At an end the comparison
of opposite axes has twice the active parameter. -/
theorem signedDifference_eq {J : Type*} (t : J → ℂ) {r : ComplementaryRootSignature J}
    {a b : WallGradeLabel J} (h : r.Crosses a b) :
    b.parameter t - a.parameter t =
      match r with
      | .end p => if a = .negative p ∧ b = .positive p then 2 * r.activeParameter t
        else r.activeParameter t
      | _ => r.activeParameter t := by
  classical
  cases r with
  | «end» p =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [WallGradeLabel.parameter, activeParameter] <;> ring
  | difference p q =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [WallGradeLabel.parameter, activeParameter] <;> ring
  | sumFixed p q =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [WallGradeLabel.parameter, activeParameter] <;> ring
  | sumMoving p q =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [WallGradeLabel.parameter, activeParameter] <;> ring

variable {R l b m : ℕ}

local notation "J" => Lemma47SplitBlock R l b
local notation "line" a:arg => (Sum.inr (Sum.inr a) : J)
local notation "plane" a:arg => (Sum.inl a : J)
local notation "sign" a:arg => (Sum.inr (Sum.inl a) : J)

/-- The larger of the thresholds for the two compact constituents in
each of the four branching rows. -/
def activeThreshold (m : ℕ) (k : Fin R → ℕ) : ComplementaryRootSignature J → ℝ
  | .end _ => (m : ℝ) + 1
  | .difference _ (.inl j) | .sumFixed _ (.inl j) => ((k j : ℝ) + 1) / 2
  | _ => 1

theorem activeParameter_re_gt
    (k : Fin R → ℕ) (S : Finset (Fin b)) (t : J → ℂ) (ℓ h v : ℝ)
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hv : 0 ≤ v) (hm : (m : ℝ) ≤ ℓ)
    (hmoving : ∀ a ∈ S, h ≤ (t (line a)).re)
    (hplane : ∀ a, |(t (plane a)).re| + ((k a : ℝ) - 1) / 2 ≤ ℓ)
    (hsign : ∀ a, |(t (sign a)).re| ≤ ℓ)
    (hfixed : ∀ a ∉ S, |(t (line a)).re| ≤ ℓ)
    (r : ComplementaryRootSignature J)
    (hr : r.Valid (prescribedWallMovingBlocks (R := R) (j := l) S)) :
    activeThreshold m k r < (r.activeParameter (plateauTrivialLineParameters S t v)).re := by
  have h := plateauTrivialLine_wall_gaps k S t ℓ h v hℓ hgap hv hm hmoving hplane hsign hfixed
  have hM {a : J} (ha : a ∈ prescribedWallMovingBlocks (R := R) (j := l) S) :
      ∃ p ∈ S, line p = a := Finset.mem_image.mp ha
  have hN {p : Fin b} (hb : line p ∉ prescribedWallMovingBlocks (R := R) (j := l) S) :
      p ∉ S := fun hp ↦ hb (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  cases r with
  | «end» a =>
    obtain ⟨p, hp, rfl⟩ := hM hr
    exact (h p hp).1
  | difference a c =>
    obtain ⟨p, hp, rfl⟩ := hM hr.1
    rcases c with q | (q | q)
    · exact (h p hp).2.1 q |>.1
    · exact (h p hp).2.2.1 q |>.1
    · exact (h p hp).2.2.2.1 q (hN hr.2) |>.1
  | sumFixed a c =>
    obtain ⟨p, hp, rfl⟩ := hM hr.1
    rcases c with q | (q | q)
    · exact (h p hp).2.1 q |>.2
    · exact (h p hp).2.2.1 q |>.2
    · exact (h p hp).2.2.2.1 q (hN hr.2) |>.2
  | sumMoving a c =>
    obtain ⟨p, hp, rfl⟩ := hM hr.1
    obtain ⟨q, hq, rfl⟩ := hM hr.2.1
    exact (h p hp).2.2.2.2 q hq

end ComplementaryRootSignature
end ClassicalFPP.SectionFour
