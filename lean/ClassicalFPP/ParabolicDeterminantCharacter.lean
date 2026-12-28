import ClassicalFPP.DeterminantUnitaryTwist
import ClassicalFPP.SectionFourCharacterTwistForms

/-! The existing nilradical determinant, regarded as a unitary character of the Levi pair. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- The character is the determinant of the actual nilradical coaction, with its trace differential. -/
def determinantPairCharacter : PairCharacter Q.leviPair where
  value := ⟨Q.determinantCharacter, Q.determinantCharacter_groupLike⟩
  differential := {
    toLinearMap := Q.determinantTrace
    map_lie' := by
      intro x y
      let j := LieSubalgebra.inclusion Q.levi_le_parabolic
      change LinearMap.trace ℂ Q.u (Q.radicalAction (j ⁅x, y⁆)) = ⁅_, _⁆
      rw [j.map_lie, Q.radicalAction.map_lie, LinearMap.trace_lie,
        Ring.lie_def, mul_comm, sub_self] }
  adjoint := Q.determinantTrace_rational
  tangent := Q.determinantTrace_tangent

/-- Unitarity follows directly from the established trace and determinant conjugation identities. -/
theorem determinantPairCharacter_unitary [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] (hP : P.AdjointDefinedOverReal) :
    Q.determinantPairCharacter.IsUnitary (Q.leviPairConjugation hP) := by
  constructor
  · intro x
    exact Q.trace_radicalAction_levi_conjugation x
  · exact Q.determinantCharacter_conjugate_mul hP

end ClassicalFPP.ProperThetaStableParabolic
