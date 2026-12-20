import ClassicalFPP.RationalStabilizerIdeal
import ClassicalFPP.TangentHopfQuotient
import ClassicalFPP.ProductCoordinateTangent

/-! Tangent lifting for the coefficient equations of a rational stabilizer. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP

/-- A tangent vector annihilating the infinitesimal stabilizer equation
lifts to the actual stabilizer quotient. This is the tangent descent
argument used for the ordinary split stabilizer in Section 4. -/
theorem exists_rationalStabilizer_tangent_lift
    {A B V : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V]
    (r : A →ₐc[ℂ] B) (hr : Function.Surjective r)
    (d : V →ₗ[ℂ] V ⊗[ℂ] A) (v : V)
    (hker : RingHom.ker r.toAlgHom.toRingHom = rationalStabilizerIdeal d v)
    (D : AlgebraicGroupLieAlgebra ℂ A)
    (hD : LinearMap.tensorComponent (tangentFunctional A D) (d v) = 0) :
    ∃ E : AlgebraicGroupLieAlgebra ℂ B, coordinateTangentMap r E = D := by
  let δ := tangentFunctional A D
  let z := d v - v ⊗ₜ[ℂ] (1 : A)
  let a (f : Module.Dual ℂ V) := TensorProduct.lid ℂ A (f.rTensor A z)
  have h1 : δ 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  have hpart : LinearMap.tensorComponent δ z = 0 := by
    dsimp only [z]
    rw [map_sub, LinearMap.tensorComponent_tmul, h1, zero_smul, sub_zero]
    exact hD
  have ha (f : Module.Dual ℂ V) : δ (a f) = 0 := by
    have he : δ.comp ((TensorProduct.lid ℂ A).toLinearMap.comp (f.rTensor A)) =
        f.comp (LinearMap.tensorComponent δ) := by
      apply TensorProduct.ext'
      intro x y
      change δ (f x • y) = f (δ y • x)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    exact (LinearMap.congr_fun he z).trans (by rw [LinearMap.comp_apply, hpart, map_zero])
  have hk : LinearMap.ker r.toCoalgHom.toLinearMap ≤ LinearMap.ker δ := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    have hx' : x ∈ RingHom.ker r.toAlgHom.toRingHom := LinearMap.mem_ker.mp hx
    rw [hker] at hx'
    change x ∈ Ideal.span (Set.range a) at hx'
    clear hx
    change δ x = 0
    induction hx' using Submodule.span_induction with
    | mem x hx => obtain ⟨f, rfl⟩ := hx; exact ha f
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul x y hy' hy =>
      have hz : r y = 0 := show y ∈ RingHom.ker r.toAlgHom.toRingHom from hker.symm ▸ hy'
      have hε : Coalgebra.counit (R := ℂ) y = 0 :=
        (CoalgHomClass.counit_comp_apply r y).symm.trans (by rw [hz, map_zero])
      change δ (x * y) = 0
      rw [tangentFunctional_mul, hε, hy, mul_zero, mul_zero, add_zero]
  obtain ⟨E, hE⟩ := exists_tangentFunctional_descend r hr D hk
  exact ⟨E, tangentFunctional_injective ((coordinateTangentMap_functional r E).trans hE)⟩

end ClassicalFPP
