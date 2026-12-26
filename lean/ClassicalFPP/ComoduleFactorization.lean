import TauCeti.Algebra.Coalgebra.Comodule.Hom
import ClassicalFPP.TensorColinearFactor
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B U V W : Type*} [AddCommGroup B] [Module ℂ B] [Coalgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]

/-- A comodule morphism whose image lies in the image of an injective
comodule morphism factors through that morphism. -/
theorem exists_factor_through_injective (i : Hom ℂ B V W) (hi : Function.Injective i)
    (f : Hom ℂ B U W) (hf : ∀ u, f u ∈ i.toLinearMap.range) :
    ∃ g : Hom ℂ B U V, i.comp g = f := by
  let e := LinearEquiv.ofInjective i.toLinearMap hi
  let g := e.symm.toLinearMap.comp (f.toLinearMap.codRestrict i.toLinearMap.range hf)
  have hg : i.toLinearMap.comp g = f.toLinearMap := by
    apply LinearMap.ext
    intro u
    exact congrArg Subtype.val (e.apply_symm_apply ⟨f u, hf u⟩)
  exact ⟨⟨g, rTensor_colinear_of_injective_factor i.toLinearMap hi g f.toLinearMap
    coact coact coact hg i.map_coact f.map_coact⟩, Hom.ext fun u ↦ LinearMap.congr_fun hg u⟩

end ClassicalFPP.RationalComodule
