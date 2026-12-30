import SharedGK.Modules.Basic
import SharedGK.Normalization.Projection
import AlgebraicFPP.ScalarCircleLift
import AlgebraicFPP.ScalarCircleSubalgebra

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

variable [NeZero n] {U V : LieSubalgebra ℂ g}

variable {h : H.Stable U} {b : H.Stable V} (π : h.Projection b)

/-- The enlarged projection acts by the given projection on the
determinant-one summand and by the identity on the scalar line. -/
def levimap : D.enlarged U →ₗ⁅ℂ⁆ D.enlarged V :=
  (D.subSplitting b).liftMap (π.π.comp (D.projectLie U)) (D.projectScalar U)

theorem levimap_first (x : D.enlarged U) :
    D.projectLie V (D.levimap π x) = π.π (D.projectLie U x) :=
  (D.subSplitting b).project_lift _ _ x

theorem levimap_second (x : D.enlarged U) :
    D.projectScalar V (D.levimap π x) = D.projectScalar U x :=
  (D.subSplitting b).scalar_lift _ _ x

theorem project_adjoint (h : H.Stable U) (k : K) (t : ℂˣ) (x : D.enlarged U) :
    D.projectLie U ((D.stable h).adjoint (D.q (k,t)) x) =
      h.adjoint k (D.projectLie U x) :=
  Subtype.ext (D.adj k t x)

theorem scalar_adjoint (h : H.Stable U) (j : J) (x : D.enlarged U) :
    D.projectScalar U ((D.stable h).adjoint j x) = D.projectScalar U x :=
  D.scalar j x

/-- The lifted Levi map is an equivariant retraction. -/
def projection : (D.stable h).Projection (D.stable b) where
  le := fun _ hx ↦ π.le hx
  π := D.levimap π
  retraction v := by
    apply D.separate
    · rw [D.levimap_first]
      exact π.retraction (D.projectLie V v)
    · rw [D.levimap_second]
      rfl
  equivariant j x := by
    obtain ⟨⟨k,t⟩,rfl⟩ := D.det.surjective j
    apply D.separate
    · rw [D.levimap_first,D.project_adjoint h,D.project_adjoint b,D.levimap_first,
        π.equivariant]
    · rw [D.levimap_second,D.scalar_adjoint h,D.scalar_adjoint b,D.levimap_second]

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
