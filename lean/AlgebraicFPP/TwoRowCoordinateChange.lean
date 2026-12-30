import AlgebraicFPP.TwoRowContraction

/-! Transport of a prescribed tensor coefficient under changes of compact coordinates. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace BilinearCoefficient
open HighestGrade SectionFive

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
local notation "L" => (U ⊗[ℂ] V) ⊗[ℂ] W
variable {T S : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup S] [Module ℂ S]
  (e : U ≃ₗ[ℂ] V) (i : T ≃ₗ[ℂ] S) (F : T →ₗ[ℂ] U ⊗[ℂ] W)

/-- Change coordinates on the two compact types, preserving the
enveloping-algebra coefficient. -/
def transport : S →ₗ[ℂ] V ⊗[ℂ] W :=
  (e.toLinearMap.rTensor W).comp (F.comp i.symm.toLinearMap)

theorem contract_transport (l : Module.Dual ℂ U) (y : T) :
    contract (l.comp e.symm.toLinearMap) (transport e i F (i y)) = contract l (F y) := by
  change contract _ (e.toLinearMap.rTensor W (F (i.symm (i y)))) = _
  rw [i.symm_apply_apply]
  generalize F y = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u w =>
    rw [LinearMap.rTensor_tmul,contract_tmul,contract_tmul,LinearMap.comp_apply]
    simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

theorem intertwines_transport (A : Module.End ℂ U) (B : Module.End ℂ V)
    (D : Module.End ℂ T) (H : Module.End ℂ S) (Z : Module.End ℂ W)
    (he : ∀ u, B (e u) = e (A u)) (hi : ∀ t, H (i t) = i (D t))
    (h : ∀ x, F (D x) = tensorAction A Z (F x)) :
    ∀ y, transport e i F (H y) = tensorAction B Z (transport e i F y) := by
  intro y
  obtain ⟨x,rfl⟩ := i.surjective y
  rw [hi]
  change e.toLinearMap.rTensor W (F (i.symm (i (D x)))) =
    tensorAction B Z (e.toLinearMap.rTensor W (F (i.symm (i x))))
  rw [i.symm_apply_apply,i.symm_apply_apply,h]
  generalize F x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul u w => simp only [tensorAction_tmul,map_add,LinearMap.rTensor_tmul,LinearEquiv.coe_coe,he]

end BilinearCoefficient

end ClassicalFPP
