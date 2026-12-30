import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.DominantGrading
import ClassicalFPP.ProjectedRelativeInducingType
import ClassicalFPP.BottomLayerApplications

/-! The common compact Cartan for successive applications of
the lowest-type correspondence. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

variable (a b : C.Weight)
  (ha : C.Dominant (fun _ ↦ True) a) (hna : a ≠ 0)
  (hb : C.Dominant (fun _ ↦ True) b) (hnb : b ≠ 0)

/-- The compact stabilizer and the differential of its Cartan
are both determined by the chosen grading. -/
def atWeight (b : C.Weight) (hb : C.Dominant (fun _ ↦ True) b) (hne : b ≠ 0) :
    BottomLayerCartan D (C.projectedParameterParabolic b hb hne) :=
  C.projectedParameterBottomLayerCartan b hb hne
    (C.projectedParameterCompactStabilizer_pointsSeparate_of_connected b
      (C.projectedParameterCompactStabilizer_connected b))
    (C.projectedParameterCompactStabilizer_connected b)

local notation "Cb" => C.atWeight b hb hnb

theorem atWeight_contains :
    (Cb).ContainsLambdaAParabolic b :=
  C.projectedParameterBottomLayerCartan_contains b hb hnb _ _

theorem atWeight_contains_of_sign
    (h : ∀ α, 0 ≤ D.weightForm a (C.root α) → 0 ≤ D.weightForm b (C.root α)) :
    (Cb).ContainsLambdaAParabolic a := by
  intro α hα
  exact (h α hα).trans_eq ((congrArg Complex.re (C.projectedParameterCompactGrading_root b α)).trans
    (Complex.ofReal_re _)).symm

theorem atWeight_grading (a : C.Weight) :
    (Cb).projectedParameterCompactGrading a = C.projectedParameterCompactGrading a := by
  rfl

theorem atWeight_restrict (μ a : C.Weight) :
    (Cb).IsLambdaA μ a ↔ C.IsLambdaA μ a := by
  rfl

theorem atWeight_repeated :
    (Cb).projectedParameterParabolic a ha hna = C.projectedParameterParabolic a ha hna := by
  rfl

variable {X : HC.{0} ρP.pair}

def onGrading (I : ABPTV.BottomLayerInput C X)
    (hc : (Cb).ContainsLambdaAParabolic I.lambdaA) :
    ABPTV.BottomLayerInput (Cb) X where
  lowestType := I.lowestType
  weight := I.weight
  lambdaA := I.lambdaA
  irreducible := I.irreducible
  lowest := I.lowest
  highest := I.highest
  dominant := I.dominant
  projection := I.projection
  contains := hc

/-- The parabolic of the projected parameter itself, with
the prescribed ambient lowest type. -/
def atProjection (I : ABPTV.BottomLayerInput C X) :
    ABPTV.BottomLayerInput
      (C.atWeight I.lambdaA I.projection.2.1
        (C.ne_zero_of_containsLambdaAParabolic I.lambdaA I.contains)) X :=
  C.onGrading I.lambdaA I.projection.2.1 _ I
    (C.atWeight_contains I.lambdaA I.projection.2.1 _)

end ClassicalFPP.BottomLayerCartan
