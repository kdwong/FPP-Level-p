import SharedGK.Modules.Basic
import ClassicalFPP.RationalStabilizerTangent

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule


variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐc[ℂ] B) (hr : Function.Surjective r) (u : A) (hu : r u = 1)
  (hk : ∀ x, r x = 0 → ∃ a, x = (u - 1) * a)

include hr hu hk in
/-- Points of the hypersurface on which the character is one. -/
theorem character_point_iff (p : A →ₐ[ℂ] ℂ) :
    (∃ v : B →ₐ[ℂ] ℂ, v.comp r.toAlgHom = p) ↔ p u = 1 := by
  constructor
  · rintro ⟨v,rfl⟩
    change v (r u) = 1
    rw [hu,map_one]
  intro hp
  have h : RingHom.ker r.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom := by
    intro x hx
    change p x = 0
    obtain ⟨a,he⟩ := hk x hx
    rw [he,map_mul,map_sub,hp,map_one,sub_self,zero_mul]
  exact ⟨r.toAlgHom.liftOfSurjective hr p h,AlgHom.liftOfSurjective_comp _ hr p h⟩

include hr hu hk in
/-- The tangent algebra of the character kernel is the kernel of
the differential, including characters of nonprimitive weight. -/
theorem character_tangent_iff (D : AlgebraicGroupLieAlgebra ℂ A) :
    (∃ E : AlgebraicGroupLieAlgebra ℂ B, coordinateTangentMap r E = D) ↔
      tangentFunctional A D u = 0 := by
  have hz {C : Type} [CommRing C] [HopfAlgebra ℂ C] (X : AlgebraicGroupLieAlgebra ℂ C) :
      tangentFunctional C X 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (X.val 1) = 0
    rw [X.val.map_one_eq_zero, map_zero]
  constructor
  · rintro ⟨E,rfl⟩
    rw [coordinateTangentMap_functional]
    change tangentFunctional B E (r u) = 0
    rw [hu,hz]
  intro hD
  have hf : LinearMap.ker r.toCoalgHom.toLinearMap ≤ LinearMap.ker (tangentFunctional A D) := by
    intro x hx
    have hε : Coalgebra.counit (R := ℂ) (u - 1) = 0 :=
      (CoalgHomClass.counit_comp_apply r _).symm.trans (by
        rw [map_sub,hu,map_one,sub_self,map_zero])
    obtain ⟨a,h⟩ := hk x (LinearMap.mem_ker.mp hx)
    apply LinearMap.mem_ker.mpr
    rw [h,tangentFunctional_mul,hε,map_sub,hD,hz,sub_self]
    simp
  obtain ⟨E,hE⟩ := exists_tangentFunctional_descend r hr D hf
  exact ⟨E,tangentFunctional_injective ((coordinateTangentMap_functional r E).trans hE)⟩

end ClassicalFPP.CompactFactor
