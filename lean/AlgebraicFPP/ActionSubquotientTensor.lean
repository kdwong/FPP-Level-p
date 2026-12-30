import AlgebraicFPP.ActionSubquotient

/-! Subquotients for tensor products of families of linear operators. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W I J : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Taking a tensor product with a fixed representation preserves a
subquotient. The maps on the two tensor products may be specified on
decomposable tensors, with a simultaneous scalar translation. -/
theorem IsActionSubquotient.tensor_right
    {Y U : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
    {d : I → Module.End ℂ W} {a : I → Module.End ℂ V} (h : IsActionSubquotient d a)
    (f : W ⊗[ℂ] Y →ₗ[ℂ] U) (hf : Function.Surjective f)
    {e : J → Module.End ℂ U} {b : J → Module.End ℂ (V ⊗[ℂ] Y)}
    (ht : ∀ j, ∃ (x : I) (L : Module.End ℂ Y) (c : ℂ),
      (∀ v y, b j (v ⊗ₜ[ℂ] y) = a x v ⊗ₜ[ℂ] y + v ⊗ₜ[ℂ] L y + c • (v ⊗ₜ[ℂ] y)) ∧
      ∀ w y, e j (f (w ⊗ₜ[ℂ] y)) =
        f (d x w ⊗ₜ[ℂ] y + w ⊗ₜ[ℂ] L y) + c • f (w ⊗ₜ[ℂ] y)) :
    IsActionSubquotient e b := by
  obtain ⟨T,_,_,i,q,hi,hq,h⟩ := h
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hl : (p.rTensor Y).comp (i.rTensor Y) = LinearMap.id := by
    apply TensorProduct.ext'
    intro v y
    simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearMap.id_apply]
    exact congrArg (fun t ↦ t ⊗ₜ[ℂ] y) (LinearMap.congr_fun hp v)
  refine ⟨T ⊗[ℂ] Y,inferInstance,inferInstance,i.rTensor Y,f.comp (q.rTensor Y),
    (show Function.LeftInverse (p.rTensor Y) (i.rTensor Y) from
      fun v ↦ LinearMap.congr_fun hl v).injective,
    hf.comp (LinearMap.rTensor_surjective Y hq),?_⟩
  intro j v
  obtain ⟨x,L,c,hb,he⟩ := ht j
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp,by simp⟩
  | add v w hv hw =>
    obtain ⟨v',hv',hv''⟩ := hv
    obtain ⟨w',hw',hw''⟩ := hw
    exact ⟨v'+w',by rw [map_add,hv',hw',map_add,map_add],by rw [map_add,hv'',hw'',map_add,map_add]⟩
  | tmul v y =>
    obtain ⟨w,hw,hw'⟩ := h x v
    refine ⟨w ⊗ₜ[ℂ] y + v ⊗ₜ[ℂ] L y + c • (v ⊗ₜ[ℂ] y),?_,?_⟩
    · simp only [map_add,map_smul,LinearMap.rTensor_tmul,hw,hb]
    · simp only [LinearMap.comp_apply,map_add,map_smul,LinearMap.rTensor_tmul,hw',he]

end ClassicalFPP
