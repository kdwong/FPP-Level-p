import ClassicalFPP.SectionEightRefinedCharacter
import ClassicalFPP.SectionEightUnitaryPacket

/-! Relative induction on one component with its prescribed character. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)
open SectionFour SectionSeven ABPTV RationalComodule

namespace StarCoordinates
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation]
  (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "idx" => Sites.componentIndex S a

/-- A relative constituent obtained by refining only the levels
corresponding to the chosen component. The labels specify the
infinitesimal character before induction on each individual block. -/
def RefinedConstituent [P.pairCoordinates.Presentation]
    (Z : Representations.{0} Q.leviPair) (u : ℝ) (B : UnitaryBlockDatum p₀ q₀) : Prop :=
  ∃ (F' : Type) (_ : CommRing F') (_ : HopfAlgebra ℂ F')
    (Q' : ProperThetaStableParabolic P F') (_ : Q'.ambientPair.Presentation)
    (V' : BottomLayerCartan D Q') (N : NestedNormalizedParabolicData Q' Q)
    (W : Representations.{0} Q'.leviPair) (θ : LeviCompactType F')
    (ξ : Module.Dual ℂ D.h) (φ : Module.Dual ℂ Q'.C.h),
    V'.compactGrading = C.diagonalElement (S.componentGrade a) ∧
    W.IsIrreducible ∧ W.IsHarishChandra ∧ V'.IsLeviLowest W θ ξ ∧
    V'.IsLeviLambdaA ξ (realCoordinateWeightMap C.basis S.signedContent -
      Q'.rhoU.comp V'.includeCompact) ∧
    ξ + 2 • V'.leviRhoCompact = C.weight S.val - 2 • (Q'.rhoU.comp V'.includeCompact) ∧
    Q'.HasLeviInfinitesimalCharacter W φ ∧ φ ∈ Q'.C.rootSystem.rootSpan ℝ ∧
    B.InducingCharacter u (fun j ↦ (C.fineBasis V' S).dualBasis.repr φ ((idx) j)) ∧
    Representations.IsSubquotient Z
      ((N.relative.rightInductionFunctor Q.levi_preservesBracket N.relative.degree).obj W)

end StarCoordinates

end ClassicalFPP.SectionEight
