import AlgebraicFPP.SphericalShiftedCharacter
import AlgebraicFPP.CentralCharacterCoordinates
import ClassicalFPP.SectionFourMatrixParameterPermutation
import AlgebraicFPP.SphericalRowSymmetry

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

/-- In the spherical principal series of the real or quaternionic
general linear group, equality of the two opposite central characters
forces reversal symmetry of the ordered split parameter. -/
theorem parameter_opposite_of_character
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : l →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (hv : v ≠ 0)
    {ν : I → ℝ} (hν : Antitone ν)
    (hχ : HasInfinitesimalCharacter d (sphericalCharacter L ν))
    (he : sphericalCharacter L (-ν) = sphericalCharacter L ν) :
    ∀ j, ν (Fin.rev j) = -ν j := by
  have hχ' : HasInfinitesimalCharacter d (sphericalCharacter L (-ν)) := by
    rw [he]
    exact hχ
  unfold sphericalCharacter at hχ hχ'
  obtain ⟨e,h⟩ := matrixShifted_parameter_permutation (N)
    (d.comp (orderedLie L).symm.toLieHom) v hv
    (sphericalRow t ν) (sphericalRow t (-ν)) (lowerCartanProjection (N))
    (lowerCartanProjection_spec (N))
    (ABPTV.character_in_coordinates (orderedLie L) hχ)
    (ABPTV.character_in_coordinates (orderedLie L) hχ')
  exact sphericalRow_opposite hν e h

end ClassicalFPP.SectionNine.CompactInduction
