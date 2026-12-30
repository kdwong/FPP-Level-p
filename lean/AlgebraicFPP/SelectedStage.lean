import AlgebraicFPP.HCSelected
import AlgebraicFPP.HarishChandraStages

/-! The actual inducing object selected by the lowest-type correspondence. -/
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

/-- Selecting the inducing object in a presentation of the compact Levi
preserves both its parameter and the given subquotient. -/
theorem exists_selectedStage (Z : letI := R
                                 SelectedCohomologicalDatum Q X) :
    letI := R
    ∃ W : SubquotientAt ha X Q hb, W.parameter = Z.parameter := by
  letI := R
  let L : HC.{0} Q.leviPresentation.pair :=
    ⟨Z.inducing,Z.inducing.isHC_iff.mpr Z.harishChandra⟩
  have hL : Simple L := (HC.simple_iff L).mpr ((GK.simple_iff Z.inducing).mpr
    ((Representations.simple_iff (P := Q.leviPair) Z.inducing).mp Z.irreducible))
  refine exists_stage_of_subquotient ha Q hb X L Z.parameter hL Z.character ?_
  exact (GK.isSubquotient_iff _ _).mpr
    ((Representations.joint_subquotient_iff (inCoordinates (P := P.pairCoordinates) R X)
      (Q.rightCohomologicalInduction Q.degree Z.inducing)).mpr Z.selected)

/-- The object of the ABPTV Levi category selected by the correspondence. -/
def selectedStage (Z : letI := R
                       SelectedCohomologicalDatum Q X) :
    SubquotientAt ha X Q hb :=
  (exists_selectedStage ha Q hb Z).choose

theorem selectedStage_parameter (Z : letI := R
                                     SelectedCohomologicalDatum Q X) :
    letI := R
    (selectedStage ha Q hb Z).parameter = Z.parameter :=
  (exists_selectedStage ha Q hb Z).choose_spec

end ClassicalFPP.ABPTV
