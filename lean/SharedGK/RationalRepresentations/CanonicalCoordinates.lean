import SharedGK.ParabolicPairs.CompactLevi
import SharedGK.Modules.Basic

/-! # Uniqueness of the coefficients of a specified group action -/

noncomputable section

open Langlands.RealCoveringGroups Langlands.HarishChandra

namespace ClassicalFPP.ABPTV
variable {K : Type} [Group K] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  (H : HarishChandraPair K g) (P : GKCoordinates H.group.Coord g)
  (hi : P.inclusion = H.embedding) (ha : action H.group P.adjoint = H.adjoint)

include hi ha in
theorem same_standard : P = standard H := by
  have h : P.adjoint = (standard H).adjoint :=
    (rational_iff_unique_coaction.mp H.rational).choose_spec.2 _ ha
  exact congrArg₂ (GKCoordinates.mk (A := H.group.Coord) (g := g)) hi h

theorem original_coaction (X : GK H) :
    letI := present H P hi ha
    Representations.coaction (P := P) X = X.coaction := by
  letI := present H P hi ha
  apply (present H P hi ha).action_injective
  refine (Representations.action_coaction (P := P) X).trans ?_
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro v
  exact (LinearMap.congr_fun (DFunLike.congr_fun X.coaction_action k) v).symm.trans
    ((present H P hi ha).action_apply X.coaction k v).symm

end ClassicalFPP.ABPTV
