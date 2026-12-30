import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.NestedAtGrading

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP
namespace BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

open SectionFour

open ABPTV


attribute [local instance 100] LieRing.ofAssociativeRing

/-- The signs of the projected grading suffice for containment of the
parabolic determined by the given projected lowest weight. -/
theorem projected_contains_of_root_signs
    (a y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hn : y ≠ 0)
    (ha : C.ContainsLambdaAParabolic a)
    (hs : ∀ γ : Q.C.h.root, 0 ≤ (γ.val Q.grading).re →
      0 ≤ (C.root γ (C.projectedParameterCompactGrading y)).re) :
    (C.atWeight y hy hn).ContainsLambdaAParabolic a := by
  refine C.atWeight_contains_of_sign a y hy hn ?_
  intro γ hγ
  have e := hs γ (ha γ hγ)
  change 0 ≤ (γ.val (C.includeCompact (C.projectedParameterCompactGrading y))).re at e
  exact e.trans_eq ((congrArg Complex.re (C.projectedParameterCompactGrading_root y γ)).trans
    (Complex.ofReal_re _))

end BottomLayerCartan
end ClassicalFPP
