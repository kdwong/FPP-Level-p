import SharedGK.Modules.Basic
import SharedGK.Normalization.OppositeComparison
import SharedGK.LieInduction.InductionEvaluation
import SharedGK.Comparison.CanonicalCounit
import ClassicalFPP.NormalizedOppositeHermitianFactorization

/-! The diagram of normalized parabolic comparisons on algebraic points. -/

noncomputable section
open Langlands.HarishChandra CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (hb : IsLinearlyReductive.{0} B)

open Representations
local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb



attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 220000
variable (Z : GK.{0} (levi Q hb))

local notation "π" => positiveProjection Q hb
local notation "ν" => negativeProjection Q hb
local notation "V" => Z
local notation "Z₀" => Q.normalizedLevi Z
local notation "V₀" => Functor.obj (HarishChandraPair.Stable.Projection.twist π) V
local notation "Y" => inflatePositive Q hb V₀
local notation "X" => inflateNegative Q hb V₀
local notation "I" => Q.oppositeInducedPair Z₀
local notation "i" => compactLieInducedGenerator Q.oppositeParabolic (GK.lieAction X)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (GK.lieAction Z₀) Q.oppositeLeviProjection)

/-- Identification of the two opposite coefficients, with the determinant twist. -/
def negativeEvaluation :
    letI := restrictedPresentation Q hb
    X ≅ Q.inflateOpposite Z₀ := by
  letI := restrictedPresentation Q hb
  exact (ν).inflate.mapIso ((determinantIdentity Q hb).app Z).symm ≪≫
    ((oppositeInflationIdentity Q hb).app Z₀).symm

/-- Evaluation identifies the two normalized opposite inductions. -/
def oppositeEvaluation :
    letI := restrictedPresentation Q hb
    fromOpposite Q hb V₀ ≅ I := by
  letI := restrictedPresentation Q hb
  exact (q).induce.mapIso (negativeEvaluation Q hb Z) ≪≫
    inductionEvaluation (restrictedPresentation Q hb) Q.ambient_preservesBracket
      Q.oppositePair_adjoint Q.opposite_inclusion Q.ambient_adjoint_differential
      (Q.inflateOpposite Z₀)

theorem oppositeEvaluation_generator (v : Z.V) :
    letI := restrictedPresentation Q hb
    GK.linear (oppositeEvaluation Q hb Z).hom (i v) = j v := by
  letI := restrictedPresentation Q hb
  exact (q).induce_generator (negativeEvaluation Q hb Z).hom v

/-- The two comparisons agree by evaluation on each opposite inducing vector. -/
theorem comparison_evaluation [P.pairCoordinates.Presentation] :
    letI := restrictedPresentation Q hb
    oppositeComparison Q hb V₀ = (oppositeEvaluation Q hb Z).hom ≫
      Q.normalizedOppositeToCoinduced Z ≫
      (normalizedCoinductionIdentity Q hb).hom.app Z := by
  letI := restrictedPresentation Q hb
  apply (p).coinduction_ext q (opposed Q hb).sum X Y
  intro v
  refine (oppositeComparison_generator Q hb V₀ v).trans (Eq.symm ?_)
  let t := Q.normalizedOppositeToCoinduced Z ≫
    (normalizedCoinductionIdentity Q hb).hom.app Z
  have he := congrArg (fun x : (I).V ↦ GK.linear ((p).coinductionAdjunction.counit.app Y)
    (GK.linear t x)) (oppositeEvaluation_generator Q hb Z v)
  refine he.trans ?_
  exact (normalizedCoinductionIdentity_evaluation Q hb Z
    (GK.linear (Q.normalizedOppositeToCoinduced Z) (j v))).trans
    ((LinearMap.congr_fun (Q.normalizedOppositeToCoinduced_counit Z) (j v)).trans
      (Q.comparisonCounit_generator Z₀ v))

end ClassicalFPP.ABPTV
