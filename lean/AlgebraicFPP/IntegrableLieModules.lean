import SharedGK.Modules.Basic
import AlgebraicFPP.CompactIntegration
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.ConnectedLieSubspaces

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)

/-- The restriction along the Lie map is the differential of a rational
representation of the given algebraic group. -/
def RationalOn (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] : Prop :=
  ∃ c : TauCeti.Comodule ℂ B V, letI := c
  ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v, lieAction V D v = ⁅j D,v⁆

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

theorem rationalOn_equiv (e : V ≃ₗ[ℂ] W)
    (he : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v, e ⁅j D,v⁆ = ⁅j D,e v⁆)
    (hW : RationalOn j W) : RationalOn j V := by
  obtain ⟨c,hc⟩ := hW
  letI := c
  letI := transport c e
  refine ⟨transport c e,fun D v ↦ ?_⟩
  apply e.injective
  exact (differential_natural D (transportHom c e) v).symm.trans
    ((hc D (e v)).trans (he D v).symm)

theorem rationalOn_sum {U : Type} [AddCommGroup U] [Module ℂ U] [LieRingModule L U]
    (hV : RationalOn j V) (hW : RationalOn j W) (e : (V × W) ≃ₗ[ℂ] U)
    (he : ∀ (x : L) (v : V) (w : W), e (⁅x,v⁆,⁅x,w⁆) = ⁅x,e (v,w)⁆) :
    RationalOn j U := by
  obtain ⟨c,hc⟩ := hV
  obtain ⟨d,hd⟩ := hW
  letI := c
  letI := d
  letI := product c d
  letI := transport (product c d) e.symm
  refine ⟨transport (product c d) e.symm,fun D u ↦ ?_⟩
  obtain ⟨⟨v,w⟩,rfl⟩ := e.surjective u
  apply e.symm.injective
  have h : e.symm (lieAction U D (e (v,w))) = lieAction (V × W) D (e.symm (e (v,w))) :=
    (differential_natural D (transportHom (product c d) e.symm) _).symm
  rw [h,← he,e.symm_apply_apply,e.symm_apply_apply]
  apply Prod.ext
  · exact (differential_natural D (productFst c d) (v,w)).symm.trans (hc D v)
  · exact (differential_natural D (productSnd c d) (v,w)).symm.trans (hd D w)

theorem rationalOn_tensor (hV : RationalOn j V) (hW : RationalOn j W) :
    RationalOn j (V ⊗[ℂ] W) := by
  obtain ⟨c,hc⟩ := hV
  obtain ⟨d,hd⟩ := hW
  letI := c
  letI := d
  letI := tensor ℂ B V W
  refine ⟨tensor ℂ B V W,fun D v ↦ ?_⟩
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero,lie_zero]
  | add x y hx hy => rw [map_add,lie_add,hx,hy]
  | tmul x y =>
    refine (differential_tensor D x y).trans ?_
    change (lieAction V D x) ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] (lieAction W D y) = _
    rw [hc,hd]
    exact (TensorProduct.LieModule.lie_tmul_right (R := ℂ) (j D) x y).symm

end InvariantDifferentials
end ABPTV
end ClassicalFPP
