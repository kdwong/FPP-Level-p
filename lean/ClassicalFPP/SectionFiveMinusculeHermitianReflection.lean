import ClassicalFPP.SectionFourSymplecticHermitianReflection
import ClassicalFPP.SectionFiveMinusculeRootCoordinates

/-! Reflection invariance of the coordinate Hermitian form on a compact symplectic factor. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "h" => minusculeCartan (I := I)
local notation "P" => IsKilling.rootSystem h

/-- The real coordinate Hermitian form of one compact symplectic factor. -/
def minusculeCoordinateHermitianForm (χ ψ : Module.Dual ℂ h) : ℝ :=
  SectionFour.symplecticCoordinateHermitianForm minusculeFullWeightBasis χ ψ

theorem minusculeCoordinateHermitianForm_reflection
    (α : (h).root) (χ ψ : Module.Dual ℂ h) :
    minusculeCoordinateHermitianForm ((P).reflection α χ) ((P).reflection α ψ) =
      minusculeCoordinateHermitianForm χ ψ :=
  SectionFour.symplecticCoordinateHermitianForm_reflection
    P minusculeFullWeightBasis minuscule_rootSystem_range α χ ψ

end ClassicalFPP.SectionFive
