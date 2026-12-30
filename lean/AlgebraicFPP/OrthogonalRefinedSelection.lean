import SharedGK.Modules.Basic
import AlgebraicFPP.RelativeProjectedSelection
import AlgebraicFPP.OrthogonalRefinedParabolic
import AlgebraicFPP.Symplectic.SelectedParameter
import AlgebraicFPP.Symplectic.NestedAtGrading

/-! Selection in the intermediate Levi, preserving the fixed
constituent of the outer parabolic. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 440000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "Ix" => Fin a ⊕ Fin b
open SectionFour SectionSeven
variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {X : HC.{0} ρP.pair}
  (I : ABPTV.BottomLayerInput C X)
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t


theorem signature_refined_selection (h23 : ABPTV.Theorem23Statement P)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (U : PositiveInterval α β ε δ t R.top R.bottom)
    (hne : ∃ i, (G₀) i = z)
    (hgrade : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i)
    (w : C.Weight) (hw : C.Dominant (fun _ ↦ True) w) (hn : w ≠ 0)
    (hc : (C.atWeight w hw hn).ContainsLambdaAParabolic I.lambdaA)
    (hg : ∀ i, ((e₀) i (C.atWeight w hw hn).compactGrading).re = Sum.elim U.x U.y i) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      let V := C.atWeight w hw hn
      let T := C.atWeight y hy hny
      ∃ (ht : T.ContainsLambdaAParabolic I.lambdaA)
        (M : NestedNormalizedParabolicData (C.projectedParameterParabolic y hy hny)
          (C.projectedParameterParabolic w hw hn)),
        let W := (C.onGrading w hw hn I hc).selectedLevi h23
        let Y := T.selectedAtFineParameter (C.onGrading y hy hny I ht) h23
        (∀ i, ((e₀) i T.compactGrading).re = intervalRefinement U.lower U.upper ((C₀) i)) ∧
        RelativePacketSubquotient M V
          (I.lambdaA - (C.projectedParameterParabolic w hw hn).rhoU.comp V.includeCompact)
          Y.inducing W.inducing := by
  exact C.selection_at_refinement I h23
    (fun H ↦ ∀ i, ((e₀) i H).re = intervalRefinement U.lower U.upper ((C₀) i)) w hw hn hc
    ((C.onGrading w hw hn I hc).selectedLevi h23)
    (signature_refined_parabolic P hθ D Q C hD s hε hδ hα hβ (R := R) U hne hgrade
      (C.projectedParameterCompactGrading w) hg)

end ClassicalFPP.SectionSix
