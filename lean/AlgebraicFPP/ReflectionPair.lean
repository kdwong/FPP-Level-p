import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionCosets
import ClassicalFPP.ProductCoordinateTangent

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
variable {K J : Type} [Group K] [Group J]

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]

/-- The inclusion on the compact groups and the projection on the
Lie algebras for a group with two components. A central summand may
act by zero, as for the positive scalar matrices in GL(N,ℝ). -/
structure ReflectionPair (H : HarishChandraPair K g) (Q : HarishChandraPair J l) where
  i : K →* J
  cosets : ReflectionCosets i
  coord : Q.group.Coord →ₐc[ℂ] H.group.Coord
  onto : Function.Surjective coord
  point (k : K) (b : Q.group.Coord) : H.group.point k (coord b) = Q.group.point (i k) b
  regular : Q.group.Regular cosets.det
  p : l →ₗ⁅ℂ⁆ g
  surjective : Function.Surjective p
  tangent (Y) : p (Q.embedding (coordinateTangentMap coord Y)) = H.embedding Y
  adj (k : K) (x : l) : p (Q.adjoint (i k) x) = H.adjoint k (p x)

namespace ReflectionPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} (C : ReflectionPair H Q)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

abbrev compact := C.cosets.induced ρ

def reflected : l →ₗ⁅ℂ⁆ Module.End ℂ V :=
  σ.comp (C.p.comp
    { toLinearMap := Q.adjoint C.cosets.r
      map_lie' := Q.map_lie C.cosets.r _ _ })

/-- The Lie algebra acts diagonally, through the given action and
its conjugate by the reflection. -/
def differential : l →ₗ⁅ℂ⁆ Module.End ℂ (V × V) where
  toFun x := (σ (C.p x)).prodMap (C.reflected σ x)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    exact Prod.ext (LinearMap.congr_fun (map_add (σ.comp C.p) x y) v.1)
      (LinearMap.congr_fun (map_add (C.reflected σ) x y) v.2)
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    exact Prod.ext (LinearMap.congr_fun (map_smul (σ.comp C.p) c x) v.1)
      (LinearMap.congr_fun (map_smul (C.reflected σ) c x) v.2)
  map_lie' {x y} := by
    apply LinearMap.ext
    intro v
    exact Prod.ext (LinearMap.congr_fun ((σ.comp C.p).map_lie x y) v.1)
      (LinearMap.congr_fun ((C.reflected σ).map_lie x y) v.2)

theorem differential_apply (x : l) (v : V × V) :
    C.differential σ x v =
      (σ (C.p x) v.1,σ (C.p (Q.adjoint C.cosets.r x)) v.2) := rfl

theorem value_differential (h : IsGKModule H ρ σ) (a : J) (x : l) (v : V × V) :
    C.cosets.value ρ a (C.differential σ x v) =
      σ (C.p (Q.adjoint a x)) (C.cosets.value ρ a v) := by
  rcases C.cosets.either a with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [C.cosets.value_pos,C.cosets.value_pos,C.adj]
    exact h.2.1 k _ v.1
  · rw [C.cosets.value_neg,C.cosets.value_neg,map_mul,Module.End.mul_apply,C.adj]
    exact h.2.1 k _ v.2

theorem compatible (h : IsGKModule H ρ σ) (a : J) (x : l) (v : V × V) :
    C.compact ρ a (C.differential σ x v) =
      C.differential σ (Q.adjoint a x) (C.compact ρ a v) := by
  unfold compact
  rw [C.cosets.induced_apply,C.cosets.induced_apply,C.value_differential ρ σ h,
    C.value_differential ρ σ h,map_mul,Module.End.mul_apply,C.differential_apply]

end ReflectionPair
end ABPTV
end ClassicalFPP
