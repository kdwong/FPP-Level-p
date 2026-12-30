import AlgebraicFPP.AngularFactors
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Spectral multipliers for an orthogonal restricted root.
Here t is twice the normalized inducing parameter. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

/-- Squaring this parameter recovers the Casimir eigenvalue up to
the common additive constant and a factor four. -/
def spectralRoot (k c : ℂ) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (4*c + k) zero_lt_two).choose

theorem spectralRoot_sq (k c : ℂ) : spectralRoot k c ^ 2 = 4*c + k :=
  (IsAlgClosed.exists_pow_nat_eq (4*c + k) zero_lt_two).choose_spec

def discriminant (k t c : ℂ) := (t+1)^2 - (4*c + k)
def cubic (k c x : ℂ) := x * ((x-1)^2 - (4*c+k))

structure SpectrumFactors (D : Set ℂ) (k t : ℂ) where
  ratio : Factors (spectralRoot k '' D) t
  regular : ∀ c ∈ D, discriminant k t c ≠ 0
  reverse : ∀ c ∈ D, discriminant k (-t) c ≠ 0

variable {D : Set ℂ} {k t : ℂ}

theorem spectrumFactors_exist (h : t ∉ exceptional (spectralRoot k '' D)) :
    Nonempty (SpectrumFactors D k t) := by
  obtain ⟨f⟩ := factors_exist h
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro c hc he
    have hr : (t+1)^2 = spectralRoot k c ^ 2 :=
      (sub_eq_zero.mp he).trans (spectralRoot_sq k c).symm
    have hm : spectralRoot k c ∈ spectralRoot k '' D := ⟨c,hc,rfl⟩
    apply h
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hr with hp | hp
    · exact Or.inr ⟨_,hm,by linear_combination -hp⟩
    · exact Or.inl (Or.inl (Or.inr ⟨_,hm,by linear_combination -hp⟩))
  · intro c hc he
    have hr : (-t+1)^2 = spectralRoot k c ^ 2 :=
      (sub_eq_zero.mp he).trans (spectralRoot_sq k c).symm
    have hm : spectralRoot k c ∈ spectralRoot k '' D := ⟨c,hc,rfl⟩
    apply h
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hr with hp | hp
    · exact Or.inl (Or.inr ⟨_,hm,by linear_combination hp⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨_,hm,by linear_combination hp⟩))

namespace SpectrumFactors

variable (F : SpectrumFactors D k t)

def value (c : ℂ) := F.ratio.value (spectralRoot k c)

def symm : SpectrumFactors D k (-t) where
  ratio := F.ratio.symm
  regular := F.reverse
  reverse := by rw [neg_neg]; exact F.regular

theorem symm_value (c : ℂ) : F.symm.value c = (F.value c)⁻¹ := rfl

theorem value_eq (c z : ℂ) (hz : z ^ 2 = 4*c + k) :
    F.value c = F.ratio.value z := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((spectralRoot_sq k c).trans hz.symm) with h | h
  · rw [value, h]
  · rw [value, h, F.ratio.even]

private theorem ratio_identity (z x y : ℂ) (h : x * (t+1+z) = y * (t-1-z)) :
    ((t+1)^2-z^2) * x = y * (((t+1)^2-z^2) + 2*(1+z)^2 - 2*(t+2)*(1+z)) := by
  linear_combination (t+1-z) * h

/-- A quadratic polynomial gives the multiplier on the three
possible Casimir eigenspaces, including coincident eigenvalues. -/
theorem interpolation (c : ℂ) (hc : c ∈ D) (b : ℂ) (hb : cubic k c (b-c) = 0) :
    discriminant k t c * (F.value b : ℂ) = (F.value c : ℂ) *
      (discriminant k t c + 2*(b-c)^2 - 2*(t+2)*(b-c)) := by
  let z := spectralRoot k c
  have hz : z ^ 2 = 4*c+k := spectralRoot_sq k c
  have hm : z ∈ spectralRoot k '' D := ⟨c,hc,rfl⟩
  rcases mul_eq_zero.mp hb with h | h
  · rw [sub_eq_zero.mp h]
    ring
  have hh := (sub_eq_zero.mp h).trans hz.symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with hp | hp
  · have hd : b-c = 1+z := by linear_combination hp
    have hr : (z+2)^2 = 4*b+k := by linear_combination hz - 4*hd
    rw [F.value_eq b _ hr, hd, discriminant, ← hz]
    exact ratio_identity z _ _ (F.ratio.up z hm)
  · have hd : b-c = 1+(-z) := by linear_combination hp
    have hr : (z-2)^2 = 4*b+k := by linear_combination hz - 4*hd
    have hu := F.ratio.down z hm
    have hu' : (F.ratio.value (z-2) : ℂ) * (t+1+(-z)) = (F.value c : ℂ) * (t-1-(-z)) := by
      rw [← sub_eq_add_neg, sub_neg_eq_add]
      exact hu
    rw [F.value_eq b _ hr, hd, discriminant, ← hz]
    simpa only [neg_sq] using ratio_identity (-z) _ _ hu'

end SpectrumFactors
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
