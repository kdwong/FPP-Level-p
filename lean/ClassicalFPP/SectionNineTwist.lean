import AlgebraicFPP.HCFirstLevel

/-! Simultaneous twisting of the source and target of a compact tensor occurrence. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
variable {G U V W U' V' : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U'] [Module ℂ U'] [AddCommGroup V'] [Module ℂ V']
  {μ : Representation ℂ G U} {τ : Representation ℂ G V}
  {μ' : Representation ℂ G U'} {τ' : Representation ℂ G V'} {χ : G → ℂ}

/-- An equivalence intertwining the first representation and a scalar
twist of the second one. Only its pointwise identity is needed here. -/
structure Twisted (χ : G → ℂ) (μ : Representation ℂ G U) (μ' : Representation ℂ G U') where
  e : U ≃ₗ[ℂ] U'
  relation (k : G) (u : U) : e (μ k u) = χ k • μ' k (e u)

namespace Twisted
variable (d : Twisted χ μ μ') (t : Twisted χ τ τ') (σ : Representation ℂ G W)

def tensor : Twisted χ (μ.tprod σ) (μ'.tprod σ) where
  e := TensorProduct.congr d.e (LinearEquiv.refl ℂ W)
  relation k z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,smul_add]
    | tmul x y =>
      change d.e (μ k x) ⊗ₜ[ℂ] σ k y = χ k • (μ' k (d.e x) ⊗ₜ[ℂ] σ k y)
      rw [d.relation,TensorProduct.smul_tmul']

include d t in
theorem occurrence (h : ∃ f : τ'.IntertwiningMap (μ'.tprod σ), f.toLinearMap ≠ 0) :
    ∃ f : τ.IntertwiningMap (μ.tprod σ), f.toLinearMap ≠ 0 := by
  obtain ⟨f,hf⟩ := h
  let D := d.tensor σ
  let g := D.e.symm.toLinearMap.comp (f.toLinearMap.comp t.e.toLinearMap)
  have hg (x : V) : D.e (g x) = f (t.e x) := D.e.apply_symm_apply _
  have he (k : G) : g.comp (τ k) = (μ.tprod σ k).comp g := by
    apply LinearMap.ext
    intro x
    apply D.e.injective
    simp only [LinearMap.comp_apply,hg,t.relation,D.relation]
    rw [map_smul]
    exact congrArg (χ k • ·) (LinearMap.congr_fun (f.isIntertwining' k) (t.e x))
  refine ⟨⟨g,he⟩,fun hz ↦ hf ?_⟩
  change g = 0 at hz
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := t.e.surjective x
  change f (t.e u) = 0
  rw [← hg,hz,LinearMap.zero_apply,map_zero]

end Twisted
end ClassicalFPP.SectionNine
