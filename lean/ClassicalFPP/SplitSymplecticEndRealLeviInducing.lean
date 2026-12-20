import ClassicalFPP.SplitSymplecticEndRealLeviCoordinates
import ClassicalFPP.SplitSymplecticEndGeneralParameterShift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-! The normalized inducing representation of the original real
symplectic line parabolic with a lower-rank symplectic inducing factor. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open ClassicalFPP.NormalizedParabolic
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable (m : ℕ)
local notation "i₀" => (0 : Fin (m + 1))
local notation "P" => realLineParabolic (m + 1) i₀
local notation "L" => symplecticGroup (Fin m) ℝ

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The paper's signed, root-normalized parabolic inducing action with an
arbitrary representation of the actual lower-rank symplectic factor. -/
def realEndOriginalNormalizedInducing (ρ : Representation ℂ L H) (x : ℂ) :
    Representation ℂ P H :=
  scalarCharacterTwist (realLineParityCharacter (m + 1) i₀ m)
    (inducing (realLeviLowerGroupHom m)
      (logRealLineCharacter (m + 1) i₀) ρ
      (complexHalfRootSum (endRestrictedRoot m) (endRestrictedRootMultiplicity m))
      (x • Algebra.linearMap ℝ ℂ))

/-- The inducing action is the signed normalized line character times the
action of the lower-rank symplectic factor. -/
theorem realEndOriginalNormalizedInducing_apply
    (ρ : Representation ℂ L H) (x : ℂ) (p : P) (v : H) :
    realEndOriginalNormalizedInducing m ρ x p v =
      (realLineEndSignedNormalizedCharacter m i₀ x p : ℂ) •
        ρ (realLeviLowerGroupHom m p) v := by
  change (realLineParityCharacter (m + 1) i₀ m p : ℂ) •
    inducing (realLeviLowerGroupHom m)
      (logRealLineCharacter (m + 1) i₀) ρ
      (complexHalfRootSum (endRestrictedRoot m) (endRestrictedRootMultiplicity m))
      (x • Algebra.linearMap ℝ ℂ) p v = _
  rw [inducing_apply, LinearMap.smul_apply, smul_smul]
  rfl

/-- The root-normalized inducing representation is the signed normalized
line character times the lower-rank representation. -/
theorem realEndOriginalNormalizedInducing_eq_twist
    (ρ : Representation ℂ L H) (x : ℂ) :
    realEndOriginalNormalizedInducing m ρ x =
      scalarCharacterTwist (realLineEndSignedNormalizedCharacter m i₀ x)
        (ρ.comp (realLeviLowerGroupHom m)) := by
  ext p v
  exact realEndOriginalNormalizedInducing_apply m ρ x p v

/-- The explicit normalized parabolic action has the paper's parity and
split-parameter exponents. -/
theorem realEndOriginalNormalizedInducing_scalar
    (ρ : Representation ℂ L H) (x : ℂ) (p : P) (v : H) :
    realEndOriginalNormalizedInducing m ρ x p v =
      ((SignType.sign (realLineScalar (m + 1) i₀ p) : ℂ) ^ m *
        Complex.exp ((x + (m + 1 : ℕ)) *
          (Real.log (realLineScalar (m + 1) i₀ p) : ℂ))) •
          ρ (realLeviLowerGroupHom m p) v := by
  rw [realEndOriginalNormalizedInducing_apply,
    realLineEndSignedNormalizedCharacter_eq,
    realLineSignedParameterCharacter_apply]

end ClassicalFPP.SplitSymplecticEnd
