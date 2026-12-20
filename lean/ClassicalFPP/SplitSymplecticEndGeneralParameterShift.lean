import ClassicalFPP.SplitSymplecticEndLineParameterCharacter
import ClassicalFPP.SplitSymplecticEndLineSignCharacter
import ClassicalFPP.SplitSymplecticEndNormalization
import ClassicalFPP.NormalizedParabolicInduction

/-! The multiplicity-weighted split parameter of the symplectic line parabolic. -/

noncomputable section
open ClassicalFPP.NormalizedParabolic
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

/-- The two positive restricted-root degrees on the active split line have
weights one and two, of multiplicities `2m` and one, respectively. -/
def endRestrictedRoot (_m : ℕ) : Bool → (ℝ →ₗ[ℝ] ℝ) :=
  fun b ↦ if b then (2 : ℝ) • LinearMap.id else LinearMap.id

def endRestrictedRootMultiplicity (m : ℕ) : Bool → ℕ :=
  fun b ↦ if b then 1 else 2 * m

/-- The half-sum of the positive restricted roots, counted with their
multiplicities, is `m+1` times the active-line logarithm. -/
theorem endRestrictedRoots_halfSum (m : ℕ) :
    complexHalfRootSum (endRestrictedRoot m) (endRestrictedRootMultiplicity m) =
      (m + 1 : ℂ) • (Algebra.linearMap ℝ ℂ) := by
  ext
  simp [complexHalfRootSum, halfRootSum_apply, endRestrictedRoot,
    endRestrictedRootMultiplicity, LinearMap.smul_apply]
  ring

/-- The multiplicity-weighted root sum agrees with the actual infinitesimal
half-modulus computed from the adjoint action on the nilradical. -/
theorem endRestrictedRoots_halfSum_eq_adjointHalfTrace (m : ℕ)
    (i : Fin (m + 1)) (a : endLineStabilizer i) :
    complexHalfRootSum (endRestrictedRoot m) (endRestrictedRootMultiplicity m) 1 *
        endLineCharacter i a =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (endNilpotentSpace i) (endParabolicAdjoint i a) := by
  rw [endRestrictedRoots_halfSum, half_endParabolicAdjoint_trace]
  simp

/-- The real parabolic character with the half-sum of positive roots added
to the complex split parameter. -/
def realLineRootNormalizedCharacter (m : ℕ) (i : Fin (m + 1)) (x : ℂ) :
    realLineParabolic (m + 1) i →* ℂˣ :=
  parameterCharacter (logRealLineCharacter (m + 1) i)
    (x • Algebra.linearMap ℝ ℂ +
      complexHalfRootSum (endRestrictedRoot m) (endRestrictedRootMultiplicity m))

theorem realLineRootNormalizedCharacter_eq (m : ℕ) (i : Fin (m + 1)) (x : ℂ) :
    realLineRootNormalizedCharacter m i x =
      realLineParameterCharacter (m + 1) i (x + (m + 1 : ℕ)) := by
  have hlin : x • Algebra.linearMap ℝ ℂ +
      complexHalfRootSum (endRestrictedRoot m) (endRestrictedRootMultiplicity m) =
        (x + (m + 1 : ℕ)) • Algebra.linearMap ℝ ℂ := by
    rw [endRestrictedRoots_halfSum]
    ext
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring
  simp only [realLineRootNormalizedCharacter, realLineParameterCharacter, hlin]

/-- The root-normalized character is the unnormalized split character
multiplied by the positive factor `|a|^(m+1)`. -/
theorem realLineRootNormalizedCharacter_apply (m : ℕ) (i : Fin (m + 1))
    (x : ℂ) (p : realLineParabolic (m + 1) i) :
    (realLineRootNormalizedCharacter m i x p : ℂ) =
      (realLineParameterCharacter (m + 1) i x p : ℂ) *
        (((|realLineScalar (m + 1) i p| : ℝ) : ℂ) ^ (m + 1)) := by
  rw [realLineRootNormalizedCharacter_eq,
    realLineParameterCharacter_apply, realLineParameterCharacter_apply]
  let a := realLineScalar (m + 1) i p
  have ha : a ≠ 0 := realLineScalar_ne_zero (m + 1) i p
  change Complex.exp ((x + (m + 1 : ℕ)) * (Real.log a : ℂ)) =
    Complex.exp (x * (Real.log a : ℂ)) * ((|a| : ℝ) : ℂ) ^ (m + 1)
  rw [add_mul, Complex.exp_add]
  congr 1
  rw [Complex.exp_nat_mul]
  congr 1
  rw [← Complex.ofReal_exp, Real.exp_log_eq_abs ha]

/-- The signed inducing character with the root-multiplicity shift. -/
def realLineEndSignedNormalizedCharacter (m : ℕ) (i : Fin (m + 1)) (x : ℂ) :
    realLineParabolic (m + 1) i →* ℂˣ :=
  realLineParityCharacter (m + 1) i m * realLineRootNormalizedCharacter m i x

theorem realLineEndSignedNormalizedCharacter_eq (m : ℕ) (i : Fin (m + 1))
    (x : ℂ) :
    realLineEndSignedNormalizedCharacter m i x =
      realLineSignedParameterCharacter (m + 1) i m (x + (m + 1 : ℕ)) := by
  rw [realLineEndSignedNormalizedCharacter, realLineSignedParameterCharacter,
    realLineRootNormalizedCharacter_eq]

end ClassicalFPP.SplitSymplecticEnd
