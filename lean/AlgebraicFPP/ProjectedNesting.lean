import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.NestedAtGrading

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 360000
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

/-- Two coarsenings of the same positive system are nested whenever
nonnegative degrees for the first are nonnegative for the second. -/
theorem projected_nesting
    (a b : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (hn : a ≠ 0)
    (hb : C.Dominant (fun _ ↦ True) b) (hm : b ≠ 0)
    (hu : ∀ α : Q.C.h.root, 0 ≤ (α.val (C.includeCompact
      (C.projectedParameterCompactGrading a))).re →
        0 ≤ (α.val (C.includeCompact (C.projectedParameterCompactGrading b))).re) :
    Nonempty (NestedNormalizedParabolicData
      (C.projectedParameterParabolic a ha hn) (C.projectedParameterParabolic b hb hm)) := by
  exact (C.atWeight a ha hn).nested_at_grading
    (C.includeCompact (C.projectedParameterCompactGrading b)) hu b hb hm rfl

end BottomLayerCartan
end ClassicalFPP
