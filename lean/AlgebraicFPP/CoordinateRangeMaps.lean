import AlgebraicFPP.ComoduleDescent

/-! Functoriality of the subspace of vectors whose coefficients descend. -/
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

open TauCeti.Comodule
variable {A B U V : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Taking a rational image preserves descent of a vector's
coefficients. The reverse implication holds for injections. -/
theorem coordinate_mem_map (φ : A →ₗc[ℂ] B)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (f : U →ₗ[ℂ] V) (hf : (f.rTensor B).comp c.coact = d.coact.comp f)
    (v : U) (hv : c.coact v ∈ LinearMap.range (φ.toLinearMap.lTensor U)) :
    d.coact (f v) ∈ LinearMap.range (φ.toLinearMap.lTensor V) := by
  obtain ⟨x,hx⟩ := hv
  refine ⟨f.rTensor A x,?_⟩
  rw [LinearMap.lTensor_rTensor_comm,hx]
  exact LinearMap.congr_fun hf _

theorem coordinate_mem_of_injective (φ : A →ₗc[ℂ] B)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (f : U →ₗ[ℂ] V) (hf : (f.rTensor B).comp c.coact = d.coact.comp f)
    (hi : Function.Injective f) (v : U)
    (hv : d.coact (f v) ∈ LinearMap.range (φ.toLinearMap.lTensor V)) :
    c.coact v ∈ LinearMap.range (φ.toLinearMap.lTensor U) := by
  obtain ⟨p,hp⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨x,hx⟩ := hv
  have he : d.coact (f v) = f.rTensor B (c.coact v) := (LinearMap.congr_fun hf v).symm
  refine ⟨p.rTensor A x,?_⟩
  rw [LinearMap.lTensor_rTensor_comm,hx,he,← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp,hp]
  simp

end ClassicalFPP.CompactFactor
