import AlgebraicFPP.SelectedStage
import ClassicalFPP.SectionSixCutInduction

/-! The shifted parameter for an outer parabolic does not depend on the
chosen presentation of its compact Levi subgroup. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule
variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hb : IsLinearlyReductive.{0} B)

local notation "R" => ambientPresentation P ha

variable {X : HC.{0} (ambient P ha)}

/-- In each proper coarsening, the Harish–Chandra constituent of the
intermediate induction gives a subquotient of the canonical derived functor.
The shift by the half-sum of the nilradical roots is unchanged. -/
theorem outerStages_of_singularization (ψ : Module.Dual ℂ Q.C.h)
    (hs : letI := ambientPresentation P ha
          SectionSix.SingularizationAt X Q ψ) :
    OuterStages ha X Q.C Q.grading ψ := by
  letI := ambientPresentation P ha
  intro H hreal hroots hle hproper
  obtain ⟨B', hB', hHopf, Q', T, Z, e, hg, hp⟩ := hs H hreal hroots hle hproper
  letI := hB'
  letI := hHopf
  letI := T
  obtain ⟨W,hw⟩ := exists_selectedStage ha Q' T.linearReductivity Z
  refine ⟨B', hB', hHopf, Q', T.linearReductivity, W, e, hg, ?_⟩
  rw [hw]
  exact hp

end ClassicalFPP.ABPTV
