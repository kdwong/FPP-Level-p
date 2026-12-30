import ClassicalFPP.TraceCovariantLie
import ClassicalFPP.ConnectedBilinearMap
import SharedGK.Modules.Structure

/-! Compact covariance on an algebraic Harish-Chandra pair. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g ι J : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix J J ℂ

namespace DualTraceFamilies
open Langlands.HarishChandra Langlands.RealCoveringGroups RationalComodule
universe u
variable [Fintype ι] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} (D : DualTraceFamilies L ι)
  {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  {P : GKCoordinates A g} (R : P.Presentation) (hK : ∀ z : A, z * z = z → z = 0 ∨ z = 1)

include hK in
/-- Compact covariance follows from the differential, even if the
matrix representation $L$ itself does not descend to the group. -/
theorem power_compact (M : GK.{u} R.pair) (m : ℕ) (k : R.K) (Y : g) (v : M.V) :
    D.power M.lieAction m (L (R.pair.adjoint k Y)) (M.compactAction k v) =
      M.compactAction k (D.power M.lieAction m (L Y) v) := by
  letI := R
  let S : Representations.{u} P := M
  let f := (D.power M.lieAction m).comp L.toLinearMap
  have hc (z : S.V) : atPoint (R.point k) S.coaction z = M.compactAction k z := by
    rw [← R.action_apply,S.action_coaction]
  have ht (Z : AlgebraicGroupLieAlgebra ℂ A) (z : S.V) :
      LinearMap.tensorComponent (tangentFunctional A Z) (S.coaction.coact z) =
      M.lieAction (P.inclusion Z) z := by
    exact LinearMap.congr_fun (S.differential Z).symm z
  have hg (Z : AlgebraicGroupLieAlgebra ℂ A) (X : g) :
      LinearMap.tensorComponent (tangentFunctional A Z) (P.adjoint.coact X) =
      ⁅P.inclusion Z,X⁆ := R.adjoint_differential Z X
  have hf (Z : AlgebraicGroupLieAlgebra ℂ A) (X : g) (w : S.V) :
      f (LinearMap.tensorComponent (tangentFunctional A Z) (P.adjoint.coact X)) w +
        f X (LinearMap.tensorComponent (tangentFunctional A Z) (S.coaction.coact w)) =
      LinearMap.tensorComponent (tangentFunctional A Z) (S.coaction.coact (f X w)) := by
    rw [hg,ht,ht]
    change D.power M.lieAction m (L ⁅P.inclusion Z,X⁆) w +
      D.power M.lieAction m (L X) (M.lieAction (P.inclusion Z) w) =
      M.lieAction (P.inclusion Z) (D.power M.lieAction m (L X) w)
    rw [LieHom.map_lie,D.power_lie_apply M.lieAction m (P.inclusion Z) (L X) w]
  have he := bilinear_equivariant_of_connected R.separates hK P.adjoint S.coaction S.coaction
    f hf (R.point k) Y v
  have ha : atPoint (R.point k) P.adjoint = R.pair.adjoint k := R.adjoint k
  rw [ha,hc,hc] at he
  exact he

end DualTraceFamilies
end ClassicalFPP
