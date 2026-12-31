import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneResidualColumns
import AlgebraicFPP.PlaneDiagonalStage

/-! A family of compact translates, untwisted on the linear factor. -/
noncomputable section
open Module LinearMap Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3000
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
open RationalComodule
variable {V W X I A B : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

local notation "ev" i:arg => (LinearMap.proj (R := ℂ) (φ := fun _ : I ↦ W) i).lTensor V

theorem function_values {z z' : V ⊗[ℂ] (I → W)}
    (h : ∀ i, (ev i) z = (ev i) z') : z = z' := by
  apply sub_eq_zero.mp
  let s := TensorProduct.comm ℂ V (I → W)
  apply s.injective
  rw [map_zero]
  let b := Module.Free.chooseBasis ℂ V
  obtain ⟨t,ht⟩ := finite_columns b (s (z - z'))
  rw [←ht t (Finset.Subset.refl _)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  suffices tensorComponent (b.coord k) (s (z - z')) = 0 by rw [this,TensorProduct.zero_tmul]
  funext i
  have e (u : V ⊗[ℂ] (I → W)) :
      tensorComponent (b.coord k) (s u) i =
      tensorComponent (b.coord k) (TensorProduct.comm ℂ V W ((ev i) u)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
    | tmul v f => rfl
  rw [e,map_sub,h,sub_self,map_zero,map_zero]
  rfl

theorem function_action (i : I) (D : End ℂ V) (z : V ⊗[ℂ] (I → W)) :
    (ev i) (D.rTensor (I → W) z) = D.rTensor W ((ev i) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v f => rfl

theorem joint_translates (c : TauCeti.Comodule ℂ A X) (d : TauCeti.Comodule ℂ B V)
    (a : I → (A →ₐ[ℂ] ℂ)) (b : I → (B →ₐ[ℂ] ℂ)) (p : X →ₗ[ℂ] V ⊗[ℂ] W) :
    ∃ f : X →ₗ[ℂ] V ⊗[ℂ] (I → W), ∀ i x,
      (ev i) (f x) = (atPoint (b i) d).rTensor W (p (atPoint (a i) c x)) := by
  have h₁ (u : V ⊗[ℂ] B) (w : W) (α : A) :
      ∃ y : V ⊗[ℂ] (I → W), ∀ i,
        (ev i) y = a i α • (tensorComponent (b i).toLinearMap u ⊗ₜ[ℂ] w) := by
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0,fun i ↦ by simp⟩
    | add u v hu hv =>
      obtain ⟨x,hx⟩ := hu
      obtain ⟨y,hy⟩ := hv
      exact ⟨x+y,fun i ↦ by rw [map_add,map_add,TensorProduct.add_tmul,smul_add,hx,hy]⟩
    | tmul v β =>
      refine ⟨v ⊗ₜ[ℂ] (fun i ↦ a i α • b i β • w),fun i ↦ ?_⟩
      change v ⊗ₜ[ℂ] (a i α • b i β • w) = _
      rw [tensorComponent_tmul,TensorProduct.tmul_smul,TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
      rfl
  have h₂ (u : V ⊗[ℂ] W) (α : A) : ∃ y : V ⊗[ℂ] (I → W), ∀ i,
      (ev i) y = a i α • (atPoint (b i) d).rTensor W u := by
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0,fun i ↦ by simp⟩
    | add u v hu hv =>
      obtain ⟨x,hx⟩ := hu
      obtain ⟨y,hy⟩ := hv
      exact ⟨x+y,fun i ↦ by rw [map_add,map_add,smul_add,hx,hy]⟩
    | tmul v w => exact h₁ (d.coact v) w α
  have h₃ (u : X ⊗[ℂ] A) : ∃ y : V ⊗[ℂ] (I → W), ∀ i,
      (ev i) y = (atPoint (b i) d).rTensor W (p (tensorComponent (a i).toLinearMap u)) := by
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0,fun i ↦ by simp⟩
    | add u v hu hv =>
      obtain ⟨x,hx⟩ := hu
      obtain ⟨y,hy⟩ := hv
      exact ⟨x+y,fun i ↦ by simp only [map_add,hx,hy]⟩
    | tmul x α =>
      obtain ⟨y,hy⟩ := h₂ (p x) α
      exact ⟨y,fun i ↦ by rw [tensorComponent_tmul,map_smul,map_smul];exact hy i⟩
  choose f hf using fun x ↦ h₃ (c.coact x)
  exact ⟨{ toFun := f
           map_add' := fun x y ↦ function_values fun i ↦ by simp only [hf,map_add]
           map_smul' := fun t x ↦ function_values fun i ↦ by simp only [hf,map_smul,RingHom.id_apply] },
         fun i x ↦ hf x i⟩

#print axioms joint_translates
end ClassicalFPP.SectionSeven.ParityTensor
