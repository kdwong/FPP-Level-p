import ClassicalFPP.CompactHeckeDensity
import ClassicalFPP.ExteriorVolumeDuality

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

variable {C ι W U : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]
  {j k : ℕ} (hm : Module.finrank ℂ W = j + k)

/-- The linear comparison between the compact Hecke and coordinate-algebra exterior terms. -/
def compactHardDualityTerm :
    algebra D ⊗[ℂ] (((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) ⊗[ℂ] U) ≃ₗ[ℂ]
      C ⊗[ℂ] ((⋀[ℂ]^k W) →ₗ[ℂ] U) :=
  (TensorProduct.congr (normalizedDensityEquiv D hD hfin i₀ h₀).symm
    (LinearEquiv.refl ℂ _)).trans (compactDualityExteriorTerm hm)

/-- Contracting the coordinate term against the antipode pullback gives the hard duality evaluation. -/
theorem compactHardDualityTerm_eval (a : C) (x : ⋀[ℂ]^j W)
    (ω : Module.Dual ℂ (⋀[ℂ]^(j + k) W)) (v : U) (f : WithConv (C →ₗ[ℂ] ℂ)) (y : ⋀[ℂ]^k W) :
    (TensorProduct.lid ℂ ((⋀[ℂ]^k W) →ₗ[ℂ] U)
      ((f.ofConv.comp (HopfAlgebra.antipode ℂ)).rTensor _
        (compactHardDualityTerm D hD hfin i₀ h₀ hm
          (normalizedDensityEquiv D hD hfin i₀ h₀ a ⊗ₜ[ℂ] ((x ⊗ₜ[ℂ] ω) ⊗ₜ[ℂ] v))))) y =
      f (HopfAlgebra.antipode ℂ a) • ω (wedgeProduct x y) • v := by
  simp only [compactHardDualityTerm, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply]
  exact compactDualityExteriorTerm_eval hm a x ω v (f.ofConv.comp (HopfAlgebra.antipode ℂ)) y

end ClassicalFPP.CompactHecke
