import SharedGK.GroupCoactions
import SharedGK.PairData

noncomputable section
open Langlands.RealCoveringGroups
namespace ClassicalFPP
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
namespace ABPTV

variable {K : Type} [Group K] (H : HarishChandraPair K g)

/-- The canonical coordinates preserve the Lie algebra and coordinate ring. -/
def standard : PairCoordinates H.group.Coord g where
  toGKCoordinates := coordinates H
  realization := .algebraic (present H (coordinates H) rfl (adjoint_action H))

abbrev standardPresentation : (standard H).toGKCoordinates.Presentation :=
  present H (coordinates H) rfl (adjoint_action H)

end ABPTV
end ClassicalFPP
