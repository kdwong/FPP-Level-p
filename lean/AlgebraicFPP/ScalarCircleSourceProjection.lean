import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleActionOnPart
import AlgebraicFPP.CentralCharacterProjection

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

namespace DeterminantPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} {n : ℕ}
  (D : DeterminantPair H Q n)
variable [NeZero n] (a : ℕ)

/-- The canonical projection onto the summand that admits extension
with scalar degree a. -/
def project : 𝟭 (GK.{0} H) ⟶ D.source a :=
  letI := Fintype.ofFinite (rootsOfUnity n ℂ)
  D.finiteCenter.projection (rootWeight n a) D.root_mul
    (rootWeight_mul n a) (rootWeight_ne n a)

abbrev embed (X : GK.{0} H) : (D.source a).obj X ⟶ X :=
  D.finiteCenter.inclusion (rootWeight n a) X

theorem project_embed (X : GK.{0} H) (v : ((D.source a).obj X).V) :
    GK.linear ((D.project a).app X) (GK.linear (D.embed a X) v) = v := by
  letI := Fintype.ofFinite (rootsOfUnity n ℂ)
  exact D.finiteCenter.projection_inclusion (rootWeight n a) D.root_mul
    (rootWeight_mul n a) (rootWeight_ne n a) X v

theorem embed_project (X : GK.{0} H)
    (h : ∀ t : rootsOfUnity n ℂ, ∀ v,
       X.compactAction (D.root t) v = rootWeight n a t • v) (v : X.V) :
    GK.linear (D.embed a X) (GK.linear ((D.project a).app X) v) = v := by
  letI := Fintype.ofFinite (rootsOfUnity n ℂ)
  exact D.finiteCenter.average_on_space (rootWeight n a) (rootWeight_ne n a) X v
    (fun t ↦ h t v)

theorem project_map {X Y : GK.{0} H} (f : X ⟶ Y) (v : X.V) :
    GK.linear ((D.project a).app Y) (GK.linear f v) =
      GK.linear ((D.source a).map f) (GK.linear ((D.project a).app X) v) :=
  LinearMap.congr_fun (congrArg (fun b : X ⟶ (D.source a).obj Y ↦ GK.linear b)
    ((D.project a).naturality f)) v

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
