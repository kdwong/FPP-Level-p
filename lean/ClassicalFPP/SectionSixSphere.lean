import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import ClassicalFPP.LorentzRootSpace

/-! The constant-function coefficient at the real orthogonal sphere end.
The multiplier is written in the coordinate of an actual Lorentz boost.
The identification of the normalized induced sections is separate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

/-- The time coordinate of the inverse Lorentz boost when the original
time coordinate is one and the active spatial coordinate is `s`. -/
def sphereDenominator (s t : ℝ) : ℝ := Real.cosh t - s * Real.sinh t

/-- The normalized spherical multiplier for an end with root half-sum `d/2`. -/
def sphereMultiplier (d x s t : ℝ) : ℝ := sphereDenominator s t ^ (-x - d / 2)

theorem sphereDenominator_hasDerivAt (s : ℝ) :
    HasDerivAt (sphereDenominator s) (-s) 0 := by
  simpa [sphereDenominator] using!
    (Real.hasDerivAt_cosh 0).sub ((Real.hasDerivAt_sinh 0).const_mul s)

/-- The infinitesimal action on constants has coefficient `x+d/2`. -/
theorem sphereMultiplier_hasDerivAt (d x s : ℝ) :
    HasDerivAt (sphereMultiplier d x s) ((x + d / 2) * s) 0 := by
  unfold sphereMultiplier
  convert (sphereDenominator_hasDerivAt s).rpow_const (p := -x - d / 2)
    (Or.inl (by simp [sphereDenominator])) using 1
  simp [sphereDenominator]
  ring

theorem sphereMultiplier_deriv (d x s : ℝ) :
    deriv (sphereMultiplier d x s) 0 = (x + d / 2) * s :=
  (sphereMultiplier_hasDerivAt d x s).deriv

/-- The root half-sum in the multiplier equals the half-sum computed
from the actual positive adjoint eigenspaces of the Lorentz Lie algebra. -/
theorem sphere_end_half_sum (d : ℕ) (i : Fin (d + 1)) :
    LorentzRankOne.positiveHalfSum i = (d : ℝ) / 2 := by
  rw [LorentzRankOne.positiveHalfSum_eq]
  simp

/-- Normalization on the constant vector and intertwining of the first
boost give the displayed scalar on the linear vector. -/
theorem sphere_normalized_scalar {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A Bplus Bminus : Module.End ℂ V) (one linear : V) (d x : ℂ)
    (hden : x + d / 2 ≠ 0) (hA : A one = one)
    (hplus : Bplus one = (x + d / 2) • linear)
    (hminus : Bminus one = (d / 2 - x) • linear)
    (hint : A.comp Bplus = Bminus.comp A) :
    A linear = ((d / 2 - x) / (d / 2 + x)) • linear := by
  have h := LinearMap.congr_fun hint one
  simp only [LinearMap.comp_apply, hplus, hminus, hA, map_smul] at h
  have he := congrArg (fun v : V ↦ (x + d / 2)⁻¹ • v) h
  simp only [smul_smul, inv_mul_cancel₀ hden, one_smul] at he
  simpa only [div_eq_mul_inv, add_comm, mul_comm] using he

end ClassicalFPP.SectionSix
