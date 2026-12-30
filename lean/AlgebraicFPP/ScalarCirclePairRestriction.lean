import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleSplitting
import AlgebraicFPP.ScalarCircleDegree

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
  {q : K × ℂˣ →* J} {p : l →ₗ⁅ℂ⁆ g} {d : l →ₗ⁅ℂ⁆ ℂ} {n : ℕ}
  (E : Determinant H.group Q.group q n)
  (S : Splitting p d (Q.embedding (axis Q.group E.scalar)))
  (hp : ∀ k t x, p (Q.adjoint (q (k,t)) x) = H.adjoint k (p x))
  (hd : ∀ j x, d (Q.adjoint j x) = d x)
  (hpT : ∀ X, p (Q.embedding (coordinateTangentMap E.r X)) = H.embedding X)
  (hdT : ∀ X, d (Q.embedding (coordinateTangentMap E.r X)) = 0)

/-- The determinant-one embedding on the compact groups, and the
unique lifting with zero scalar part on the Lie algebras. -/
def subgroup : PairHom H Q where
  hom := q.comp (MonoidHom.inl K ℂˣ)
  lie := S.inclusion
  coord := E.r
  point := E.subgroup
  embedding X := S.separate _ _ ((S.project_inclusion _).trans (hpT X).symm)
    ((S.scalar_inclusion _).trans (hdT X).symm)
  adjoint k x := by
    change S.inclusion (H.adjoint k x) = Q.adjoint (q (k,1)) (S.inclusion x)
    apply S.separate
    · rw [S.project_inclusion,hp,S.project_inclusion]
    · rw [S.scalar_inclusion,hd,S.scalar_inclusion]

include hp hd hpT hdT in
theorem restriction [NeZero n] (a : ℕ) (X : HC.{0} Q) (hX : Simple X)
    (hx : HasDegree q a X.obj) :
    ∃ Y : HC.{0} H, Simple Y ∧ Y.obj = (subgroup E S hp hd hpT hdT).restrict.obj X.obj :=
  simple_of_degree (subgroup E S hp hd hpT hdT) q p d a E (fun _ ↦ rfl)
    S.sum X hX hx

end ScalarCircle
end ABPTV
end ClassicalFPP
