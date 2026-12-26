import ClassicalFPP.CompactDerivedCoroot

/-! The action of the centre on a tensor of two cyclic modules
for the derived ideal. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (J : LieIdeal ℂ g)
  {M E : Type} [AddCommGroup M] [Module ℂ M] [LieRingModule g M] [LieModule ℂ g M]
  [AddCommGroup E] [Module ℂ E] [LieRingModule g E] [LieModule ℂ g E]

theorem central_on_span {z : g} (hz : z ∈ center ℂ g) {s : ℂ} {v : M}
    (hv : ⁅z,v⁆ = s • v) {w : M} (hw : w ∈ LieSubmodule.lieSpan ℂ J {v}) :
    ⁅z,w⁆ = s • w := by
  induction hw using LieSubmodule.lieSpan_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hv
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add,hx,hy,smul_add]
  | smul a x _ hx => rw [lie_smul,hx,smul_comm]
  | lie x y _ hy =>
    change ⁅z,⁅(x : g), y⁆⁆ = s • ⁅(x : g), y⁆
    have h := LieModule.commute_toEnd_of_mem_center_left M hz (x : g)
    exact (LinearMap.congr_fun h.eq y).trans (by
      change ⁅(x : g), ⁅z,y⁆⁆ = _
      rw [hy, lie_smul])

def tensorInclusion (W : LieSubmodule ℂ J M) (Z : LieSubmodule ℂ J E) :
    W ⊗[ℂ] Z →ₗ[ℂ] M ⊗[ℂ] E :=
  TensorProduct.map W.toSubmodule.subtype Z.toSubmodule.subtype

omit [LieModule ℂ g M] [LieModule ℂ g E] in
theorem tensorInclusion_injective (W : LieSubmodule ℂ J M) (Z : LieSubmodule ℂ J E) :
    Function.Injective (tensorInclusion J W Z) :=
  TensorProduct.map_injective_of_flat_flat _ _ W.toSubmodule.subtype_injective
    Z.toSubmodule.subtype_injective

theorem tensorInclusion_lie (W : LieSubmodule ℂ J M) (Z : LieSubmodule ℂ J E)
    (X : J) (t : W ⊗[ℂ] Z) :
    ⁅(X : g),tensorInclusion J W Z t⁆ = tensorInclusion J W Z ⁅X,t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, lie_add, hx, hy]
  | tmul x y =>
    simp only [tensorInclusion, TensorProduct.map_tmul, TensorProduct.LieModule.lie_tmul_right,
      map_add]
    rfl

theorem tensorInclusion_center {z : g} (hz : z ∈ center ℂ g) {s r : ℂ} {v : M} {u : E}
    (hv : ⁅z,v⁆ = s • v) (hu : ⁅z,u⁆ = r • u)
    (t : (LieSubmodule.lieSpan ℂ J {v}) ⊗[ℂ] (LieSubmodule.lieSpan ℂ J {u})) :
    ⁅z,tensorInclusion J _ _ t⁆ = (s + r) • tensorInclusion J _ _ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, lie_add, hx, hy, smul_add]
  | tmul x y =>
    change ⁅z,(x : M) ⊗ₜ[ℂ] (y : E)⁆ = (s + r) • ((x : M) ⊗ₜ[ℂ] (y : E))
    rw [TensorProduct.LieModule.lie_tmul_right, central_on_span J hz hv x.property, central_on_span J hz hu y.property,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]

end ClassicalFPP.SectionSeven
