import SharedGK.Evaluation
import SharedGK.SameCoordinates
import SharedGK.CompactLevi

/-! The five coordinate systems used in cohomological induction coincide
with the canonical coordinates of their algebraic Harish–Chandra pairs. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)


theorem ambient_same (P : CartanPair A₀ g₀) :
    P.pairCoordinates.Same (standard (ambient P ha)) :=
  same_standard (ambient P ha) P.pairCoordinates rfl rfl

theorem restricted_same :
    Q.ambientPair.Same (standard (restricted Q hb)) :=
  same_standard (restricted Q hb) Q.ambientPair rfl rfl

/-- Evaluate a coefficient calculation on its prescribed compact group.
Only the coefficient calculations require this comparison. -/
abbrev ambientIdentity (P : CartanPair A₀ g₀) :
    GKModule.{0} P.pairCoordinates ≌ GK.{0} (ambient P ha) :=
  GKModule.presentation (ambientPresentation P ha)

abbrev restrictedIdentity : GKModule.{0} Q.ambientPair ≌ GK.{0} (restricted Q hb) :=
  GKModule.presentation (restrictedPresentation Q hb)

abbrev parabolicIdentity : GKModule.{0} Q.parabolicPair ≌ GK.{0} (parabolic Q hb) :=
  GKModule.presentation (parabolicPresentation Q hb)

abbrev oppositeIdentity : GKModule.{0} Q.oppositePair ≌ GK.{0} (opposite Q hb) :=
  GKModule.presentation (oppositePresentation Q hb)

abbrev leviIdentity : GKModule.{0} Q.leviPair ≌ GK.{0} (levi Q hb) :=
  GKModule.presentation (leviPresentation Q hb)

/-- The evaluation of a given module is unchanged by identifying the two
sets of coordinates. -/
theorem ambient_joint (X : GKModule.{0} P.pairCoordinates) :
    ((ambientIdentity ha P).functor.obj X).toJointRepresentation =
      X.joint (ambientPresentation P ha) := rfl

theorem levi_joint (Z : GKModule.{0} Q.leviPair) :
    ((leviIdentity Q hb).functor.obj Z).toJointRepresentation =
      Z.joint (leviPresentation Q hb) := rfl

end ClassicalFPP.ABPTV
