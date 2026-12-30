import ClassicalFPP.SectionEightPacketImplication
import ClassicalFPP.SectionEightOrdinaryPacket
import AlgebraicFPP.InducedUnitarySummand

/-! Identification of the ordinary unitary component by a lowest compact type in the induced series. -/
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

variable [P.pairCoordinates.Presentation]

/-- Restriction to the ordinary inducing series for the prescribed
angular weights and exponents at every positive grade. -/
def InducedPacketComparison : Prop :=
  C.UnitaryPacketRule (fun _ _ _ Q _ V S hg a ha Z u B _ ↦
    InducedUnitarySummand (C.unitaryLie V S hg a ha)
      (C.componentInclusion (Q := Q) S a) Z u B)

theorem ordinary_of_induced_packet (hs : C.InducedPacketComparison) :
    C.OrdinaryPacketComparison := by
  refine UnitaryPacketRule.imp C
    (test := (fun _ _ _ Q _ V S hg a ha Z u B _ ↦
        InducedUnitarySummand (C.unitaryLie V S hg a ha)
          (C.componentInclusion (Q := Q) S a) Z u B))
    (test' := (fun _ _ _ Q _ V S hg a ha Z u B hB ↦
        OrdinaryUnitarySummand (C.unitaryLie V S hg a ha)
          (C.componentInclusion (Q := Q) S a) Z u B hB)) hs ?_
  intro F i l Q R V S hg a ha Z u B hB h
  exact InducedUnitarySummand.ordinary h hB

end StarCoordinates

end ClassicalFPP.SectionEight
