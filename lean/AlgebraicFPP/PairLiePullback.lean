import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.ComplexPoints

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

attribute [local instance 100] LieRing.ofAssociativeRing
variable {J g l : Type} [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  (Q : HarishChandraPair J g) (e : l ≃ₗ⁅ℂ⁆ g)

def changeLieAction : Representation ℂ J l where
  toFun k := e.symm.toLinearMap.comp ((Q.adjoint k).comp e.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro x
    change e.symm (Q.adjoint 1 (e x)) = x
    rw [map_one,Module.End.one_apply,e.symm_apply_apply]
  map_mul' k h := by
    apply LinearMap.ext
    intro x
    change e.symm (Q.adjoint (k*h) (e x)) =
      e.symm (Q.adjoint k (e (e.symm (Q.adjoint h (e x)))))
    rw [map_mul,Module.End.mul_apply,e.apply_symm_apply]

/-- Rewrite the Lie algebra of an algebraic pair along an isomorphism.
The compact group and its coordinate algebra are unchanged. -/
def changeLie : HarishChandraPair J l where
  group := Q.group
  reductive := Q.reductive
  finite := by
    letI := Q.finite
    exact Module.Finite.of_injective e.toLinearMap e.injective
  embedding := e.symm.toLieHom.comp Q.embedding
  injective := e.symm.injective.comp Q.injective
  adjoint := changeLieAction Q e
  rational := by
    letI := Q.finite
    letI : FiniteDimensional ℂ l := Module.Finite.of_injective e.toLinearMap e.injective
    refine ⟨fun x ↦ ⟨⊤,by trivial,?_⟩,?_⟩
    · change Module.Finite ℂ (⊤ : Submodule ℂ l)
      infer_instance
    · intro v f
      exact Q.rational.2 (e v) (f.comp e.symm.toLinearMap)
  map_lie k x y := by
    change e.symm (Q.adjoint k (e ⁅x,y⁆)) =
      ⁅e.symm (Q.adjoint k (e x)),e.symm (Q.adjoint k (e y))⁆
    rw [e.map_lie,Q.map_lie,e.symm.map_lie]
  equivariant k X := by
    obtain ⟨Z,hz,he⟩ := Q.equivariant k X
    refine ⟨Z,hz,?_⟩
    change e.symm (Q.embedding Z) = e.symm (Q.adjoint k (e (e.symm (Q.embedding X))))
    rw [he,e.apply_symm_apply]
  differential X := by
    intro v f
    obtain ⟨a,ha,hd⟩ := Q.differential X (e v) (f.comp e.symm.toLinearMap)
    refine ⟨a,ha,?_⟩
    change Q.group.tangent X a = f ⁅e.symm (Q.embedding X),v⁆
    rw [hd]
    change f (e.symm ⁅Q.embedding X,e v⁆) = _
    rw [e.symm.map_lie,e.symm_apply_apply]

theorem changeLie_module {V : Type} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ J V} {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : IsGKModule Q τ d) :
    IsGKModule (changeLie Q e) τ (d.comp e.toLieHom) := by
  refine ⟨h.1,?_,?_⟩
  · intro k X v
    change τ k (d (e X) v) = d (e (e.symm (Q.adjoint k (e X)))) (τ k v)
    rw [e.apply_symm_apply]
    exact h.2.1 k (e X) v
  · intro Y
    change Q.group.HasDifferential τ Y (d (e (e.symm (Q.embedding Y))))
    rw [e.apply_symm_apply]
    exact h.2.2 Y

end ABPTV.ScalarCircle
end ClassicalFPP
