import AlgebraicFPP.SplitInductionGeometry
import AlgebraicFPP.Symplectic.OrdinaryEvaluationAll
import ClassicalFPP.CartanOrdinaryReciprocity

/-! Compact reciprocity for every normalized parameter of a split grading. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule SectionSix ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

variable (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)

variable (hp : complexificationLieEquiv P.theta H = -H)
  [P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
local notation "N" => splitInduction P H K hP hr hp


theorem split_allParameterEvaluations :
    P.AllParameterEvaluations (splitLevi P H) N := by
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) :=
    fun a b h ↦ K.separating a b (fun k ↦ h _)
  intro χ Z V hV hM c
  exact P.ordinaryParameterEvaluation_bijective (splitLevi P H) (N) hA
    (split_induction_sum P H K hP hr hp) (split_induction_tangent P H K hP hr hp) χ Z c

end ClassicalFPP.OrdinaryGrading
