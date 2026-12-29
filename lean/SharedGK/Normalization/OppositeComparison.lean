import SharedGK.Modules.Basic
import SharedGK.LieInduction.InducedComparison
import SharedGK.Normalization.PBWEvaluation
import SharedGK.ParabolicPairs.LeviProjections

/-! Comparison between opposite induction and coinduction before the determinant twist. -/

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
  (hb : IsLinearlyReductive.{0} B)

attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 50000
set_option maxRecDepth 480
set_option pp.proofs false
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb
local notation "π" => positiveProjection Q hb
local notation "ν" => negativeProjection Q hb
local notation "J" => levi Q hb
variable (W : GK.{0} (leviStable Q hb).pair)

abbrev inflatePositive : GK.{0} (parabolicStable Q hb).pair := (π).inflate.obj W

abbrev inflateNegative : GK.{0} (oppositeStable Q hb).pair := (ν).inflate.obj W

abbrev fromOpposite : GK.{0} (restricted Q hb) :=
  (q).inducedSpace (inflateNegative Q hb W)

abbrev intoCoinduction : GK.{0} (restricted Q hb) :=
  (p).coinduce.obj (inflatePositive Q hb W)

local notation "Y" => inflatePositive Q hb W
local notation "Z" => inflateNegative Q hb W
local notation "I" => fromOpposite Q hb W
local notation "D" => intoCoinduction Q hb W
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (GK.lieAction Z)

/-- There is a comparison whose evaluation is the identity on the inducing vectors. -/
theorem exists_oppositeComparison :
    ∃ f : I ⟶ D, ∀ v : W.V,
      GK.linear ((p).coinductionAdjunction.counit.app Y) (GK.linear f (j v)) = v :=
  (p).exists_coinduction_morphism q (opposed Q hb).sum Z Y
    (LinearMap.id : W.V →ₗ[ℂ] W.V) (fun _ _ ↦ rfl) (exists_parabolic_evaluation Q W.lieAction)

/-- The canonical comparison from opposite induction to rational coinduction. -/
def oppositeComparison : I ⟶ D :=
  (exists_oppositeComparison Q hb W).choose

theorem oppositeComparison_generator (v : W.V) :
    GK.linear ((p).coinductionAdjunction.counit.app Y)
      (GK.linear (oppositeComparison Q hb W) (j v)) = v :=
  (exists_oppositeComparison Q hb W).choose_spec v

end ClassicalFPP.ABPTV
