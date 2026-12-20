import ClassicalFPP.SplitSymplecticEndRankOneLieGroup
import ClassicalFPP.SplitSymplecticEndRankOneModulus
import ClassicalFPP.SplitSymplecticEndLineParameterCharacter
import ClassicalFPP.NormalizedParabolicInduction

/-!
# The normalized inducing character in the original rank-one symplectic group

For the trivial complementary symplectic representation `H₀`, the finite
Cartan representation is trivial. The normalized inducing action on the
original real-line parabolic is the split character with exponent `x + 1`.
The shift by one is the positive half-modulus established by conjugation on
the original unipotent subgroup.
-/

noncomputable section
open Representation ClassicalFPP.NormalizedParabolic
open ClassicalFPP.SplitSymplecticEnd
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

/-- The unique positive restricted root of the rank-one line parabolic has
weight twice the active-line logarithm. -/
def rankOnePositiveRoots : Finset (ℝ →ₗ[ℝ] ℝ) :=
  { (2 : ℝ) • LinearMap.id }

/-- The half-sum of the rank-one positive roots is the active-line
logarithm. -/
theorem rankOnePositiveRoots_halfSum :
    (Algebra.linearMap ℝ ℂ) =
      (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
        (∑ α ∈ rankOnePositiveRoots, α) := by
  ext
  simp [rankOnePositiveRoots, LinearMap.smul_apply, smul_eq_mul]

/-- The original rank-one normalized inducing representation, with trivial
complementary symplectic factor and parameter `x`. -/
def rankOneOriginalInducingRepresentation (x : ℂ) :
    Representation ℂ (realLineParabolic 1 0) ℂ :=
  inducing (1 : realLineParabolic 1 0 →* PUnit.{1})
    (logRealLineCharacter 1 0)
    (Representation.trivial ℂ PUnit.{1} ℂ)
    (Algebra.linearMap ℝ ℂ)
    (x • Algebra.linearMap ℝ ℂ)

/-- The original normalized inducing action is precisely the split character
of exponent `x + 1`. -/
theorem rankOneOriginalInducingRepresentation_apply (x : ℂ)
    (p : realLineParabolic 1 0) (z : ℂ) :
    rankOneOriginalInducingRepresentation x p z =
      (realLineParameterCharacter 1 0 (x + 1) p : ℂ) • z := by
  rw [rankOneOriginalInducingRepresentation, inducing_apply,
    realLineParameterCharacter_apply]
  change Complex.exp
      (x * (Real.log (realLineCharacter 1 0 p).val : ℂ) +
        (Real.log (realLineCharacter 1 0 p).val : ℂ)) • z =
      Complex.exp ((x + 1) * (Real.log (realLineCharacter 1 0 p).val : ℂ)) • z
  congr 1
  ring_nf

/-- The original rank-one inducing action agrees with the library's
normalized action for the actual positive restricted root. -/
theorem rankOneOriginalInducingRepresentation_eq_normalizedRoots (x : ℂ) :
    rankOneOriginalInducingRepresentation x =
      normalizedInducingRepresentation
        (1 : realLineParabolic 1 0 →* PUnit.{1})
        (logRealLineCharacter 1 0)
        (Representation.trivial ℂ PUnit.{1} ℂ)
        rankOnePositiveRoots (x • Algebra.linearMap ℝ ℂ) := by
  exact inducing_eq_original
    (1 : realLineParabolic 1 0 →* PUnit.{1})
    (logRealLineCharacter 1 0)
    (Representation.trivial ℂ PUnit.{1} ℂ)
    (Algebra.linearMap ℝ ℂ) (x • Algebra.linearMap ℝ ℂ)
    rankOnePositiveRoots rankOnePositiveRoots_halfSum

/-- The smooth compact-finite normalized principal series of the original
rank-one real symplectic group with the paper's trivial complementary factor
`H₀` and split parameter `x`. -/
def rankOneOriginalPrincipalSeries (x : ℂ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  exact principalSeries 𝓘(ℝ, ℝ × ℝ × ℝ)
    (realLineParabolic 1 0)
    (symplecticOrthogonalSubgroup (Fin 1))
    (1 : realLineParabolic 1 0 →* PUnit.{1})
    (logRealLineCharacter 1 0)
    (Representation.trivial ℂ PUnit.{1} ℂ)
    (Algebra.linearMap ℝ ℂ)
    (x • Algebra.linearMap ℝ ℂ)

/-- The differentiated action on the original rank-one normalized principal
series is the complexification of differentiated right translation. -/
def rankOneOriginalLieAction (x : ℂ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  exact lieAction 𝓘(ℝ, ℝ × ℝ × ℝ)
    (realLineParabolic 1 0)
    (symplecticOrthogonalSubgroup (Fin 1))
    (1 : realLineParabolic 1 0 →* PUnit.{1})
    (logRealLineCharacter 1 0)
    (Representation.trivial ℂ PUnit.{1} ℂ)
    (Algebra.linearMap ℝ ℂ)
    (x • Algebra.linearMap ℝ ℂ)

end ClassicalFPP.SplitSymplecticEnd
