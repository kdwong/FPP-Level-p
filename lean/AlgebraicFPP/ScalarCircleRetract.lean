import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleRestriction

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

namespace ScalarCircle
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  (r : PairHom H Q) (q : K × ℂˣ →* J) (p : l →ₗ⁅ℂ⁆ g)
  (d : l →ₗ⁅ℂ⁆ ℂ) (a : ℕ)

/-- Extension followed by restriction recovers the given module via
the same linear change of variables. -/
def restrictionIso (hr : ∀ k, r.hom k = q (k,1))
    (hi : ∀ x, p (r.lie x) = x) (hz : ∀ x, d (r.lie x) = 0)
    {X : GK.{0} H} {Y : GK.{0} Q} (e : X.V ≃ₗ[ℂ] Y.V)
    (he : Extends q a X.compactAction Y.compactAction e)
    (hl : ∀ x v, Y.lieAction x (e v) = e (X.lieAction (p x) v) + ((a : ℂ) * d x) • e v) :
    X ≅ r.restrict.obj Y := by
  refine GK.isoOfLinearEquiv e ?_ ?_
  · intro k v
    change e (X.compactAction k v) = Y.compactAction (r.hom k) (e v)
    rw [hr,he.restrict]
  · intro x v
    change e (X.lieAction x v) = Y.lieAction (r.lie x) (e v)
    rw [hl,hi,hz,mul_zero,zero_smul,add_zero]

theorem degree_of_extension {X : GK.{0} H} {Y : GK.{0} Q} (e : X.V ≃ₗ[ℂ] Y.V)
    (he : Extends q a X.compactAction Y.compactAction e) : HasDegree q a Y := by
  intro t w
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [he,map_one,Module.End.one_apply]

end ScalarCircle
end ABPTV
end ClassicalFPP
