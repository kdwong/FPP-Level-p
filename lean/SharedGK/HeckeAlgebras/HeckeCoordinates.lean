import SharedGK.Modules.Basic
import SharedGK.CompactFunctors.CompactRestriction
import SharedGK.RationalRepresentations.StandardCoordinates
import SharedGK.Modules.Structure
import SharedGK.RationalRepresentations.Reductivity
import SharedGK.HeckeAlgebras.PairRestrictionData
import ClassicalFPP.CompactCoalgebraDecomposition

/-! Coordinate coalgebras for convolution and their restriction between the given groups. -/

noncomputable section
open CategoryTheory ClassicalFPP ClassicalFPP.ABPTV ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace Langlands.HarishChandra.GK

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g] (H : HarishChandraPair K g)

/-- The finite coefficient coalgebras of the regular representation,
including the trivial summand. -/
def blocks : FiniteCoalgebraDecomposition H.group.Coord :=
  Classical.choice (nonempty_finiteCoalgebraDecomposition
    (standardPresentation H).separates (standardPresentation H).linearReductivity)


end Langlands.HarishChandra.GK

namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)

private theorem contraction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (l : L) (t : V ⊗[ℂ] H.group.Coord) :
    LinearMap.tensorComponent (J.group.point l).toLinearMap
      (r.coordinate.toCoalgHom.toLinearMap.lTensor V t) =
      LinearMap.tensorComponent (H.group.point (r.hom l)).toLinearMap t := by
  rw [← r.pullback, LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

/-- Restriction in coordinates is determined by the given map of groups. -/
def restriction : GKCoordinates.CompactRestriction (standard H) (standard J) where
  coordinate := r.coordinate
  tangent := r.tangent
  inclusion_eq := r.embedding
  tangent_eq := r.differential
  adjoint_eq := by
    apply LinearMap.ext
    intro x
    apply tensor_eq_of_algebraicPoints (standardPresentation J).separates
    intro p
    obtain ⟨l, rfl⟩ := J.group.point.surjective p
    rw [LinearMap.comp_apply, r.contraction]
    change action J.group (coordinates J).adjoint l x =
      action H.group (coordinates H).adjoint (r.hom l) x
    rw [adjoint_action, adjoint_action, r.adjoint]


end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
