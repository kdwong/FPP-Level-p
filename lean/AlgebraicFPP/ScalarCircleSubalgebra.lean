import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCirclePair
import SharedGK.LieInduction.Stable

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

/-- The inverse image of a Lie subalgebra, containing the full scalar
direction. -/
abbrev enlarged (U : LieSubalgebra ℂ g) : LieSubalgebra ℂ l := U.comap D.p

theorem stable (h : H.Stable U) : Q.Stable (D.enlarged U) where
  contains Y := by
    obtain ⟨X,hX,_⟩ := D.tangents Y
    change D.p (Q.embedding Y) ∈ U
    rw [hX]
    exact h.contains X
  invariant j x hx := by
    obtain ⟨⟨k,t⟩,rfl⟩ := D.det.surjective j
    change D.p (Q.adjoint (D.q (k,t)) x) ∈ U
    rw [D.adj]
    exact h.invariant k (D.p x) hx

/-- Restriction of the determinant-one projection. -/
def projectLie (U : LieSubalgebra ℂ g) : D.enlarged U →ₗ⁅ℂ⁆ U where
  toLinearMap := (D.p.toLinearMap.comp (D.enlarged U).incl.toLinearMap).codRestrict
    U.toSubmodule (fun x ↦ x.property)
  map_lie' {x y} := Subtype.ext (D.p.map_lie (x : l) (y : l))

theorem projectLie_val (x : D.enlarged U) : (D.projectLie U x : g) = D.p x := rfl

/-- Restriction of the projection onto the scalar line. -/
abbrev projectScalar (U : LieSubalgebra ℂ g) : D.enlarged U →ₗ⁅ℂ⁆ ℂ :=
  D.d.comp (D.enlarged U).incl

theorem separate (x y : D.enlarged U)
    (hp : D.projectLie U x = D.projectLie U y)
    (hd : D.projectScalar U x = D.projectScalar U y) : x = y :=
  Subtype.ext (D.split.separate _ _ (congrArg Subtype.val hp) hd)

theorem subSplitting (h : H.Stable U) :
    Splitting (D.projectLie U) (D.projectScalar U)
      ((D.stable h).embedding (axis Q.group D.det.scalar)) where
  onto x := by
    obtain ⟨y,hy⟩ := D.split.onto (x : g)
    have hY : y ∈ D.enlarged U := by
      change D.p y ∈ U
      rw [hy]
      exact x.property
    exact ⟨⟨y,hY⟩,Subtype.ext hy⟩
  separate := D.separate
  projected := Subtype.ext D.split.projected
  normalized := D.split.normalized

/-- The determinant equation is unchanged on restriction to an invariant
Lie subalgebra containing the compact directions. -/
def restrict (h : H.Stable U) : DeterminantPair h.pair (D.stable h).pair n where
  q := D.q
  p := D.projectLie U
  d := D.projectScalar U
  det := D.det
  split := D.subSplitting h
  adj k t x := Subtype.ext (D.adj k t x)
  scalar j x := D.scalar j x
  tangent X := Subtype.ext (D.tangent X)
  zero X := D.zero X

theorem sub_inclusion (h : H.Stable U) (x : U) :
    ((D.restrict h).split.inclusion x : l) = D.split.inclusion (x : g) := by
  apply D.split.separate
  · exact (congrArg Subtype.val ((D.restrict h).split.project_inclusion x)).trans
      (D.split.project_inclusion _).symm
  · exact ((D.restrict h).split.scalar_inclusion x).trans (D.split.scalar_inclusion _).symm

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
