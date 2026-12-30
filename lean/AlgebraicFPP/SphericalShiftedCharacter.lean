import AlgebraicFPP.SphericalDiagonalExponent
import ClassicalFPP.MatrixDiagonalCharacter
import AlgebraicFPP.SphericalCartanShift

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n t : ℕ}
local notation "I" => Fin (n+1)
local notation "T" => Fin t
local notation "J" => Fin (n+1) × Fin t
local notation "N" => (n+1)*t
local notation "Full" => Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ
local notation "Flat" => Matrix (Fin ((n+1)*t)) (Fin ((n+1)*t)) ℂ

variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ)

variable [NeZero t]

/-- The infinitesimal character at the row of the spherical parameter,
computed in the full matrix algebra. -/
def sphericalCharacter (ν : I → ℝ) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ :=
  (matrixShiftedCartanCharacter (N) (lowerCartanProjection (N)) (sphericalRow t ν)).comp
    (envelopingCenterMapOfLieEquiv (orderedLie L))

theorem sphericalCharacter_eq (ν : I → ℝ) :
    sphericalCharacter L ν =
      matrixDiagonalCharacter (N) (orderedLie L) (diagonalExponent t ν) := by
  unfold sphericalCharacter matrixShiftedCartanCharacter
  rw [sphericalRow_sub_rho]
  rfl

end ClassicalFPP.SectionNine.CompactInduction
