import ClassicalFPP.InflatedFirstLevel
import ClassicalFPP.ComplexPointFamily

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

variable {A B : Type*} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]

/-- An injective real coordinate map remains injective after complexification. -/
theorem complexifiedCoordinate_injective (ψ : A →ₐc[ℝ] B) (hψ : Function.Injective ψ) :
    Function.Injective (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) ψ) :=
  TensorProduct.map_injective_of_flat_flat (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ψ.toLinearMap
    Function.injective_id hψ

theorem finiteMultiplicities_corestrict {A B U : Type*}
    [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [AddCommGroup U] [Module ℂ U]
    (φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] B)) (hφ : Function.Injective φ)
    (c : RationalRepresentation A U) (hc : HasFiniteMultiplicities c) :
    HasFiniteMultiplicities (corestrictRationalComodule φ c) := by
  classical
  let _ := c
  let _ := corestrictRationalComodule φ c
  intro n d hs
  let _ := d
  let σ : CompactType B := ⟨n, d, hs⟩
  by_cases ho : σ.Occurs (corestrictRationalComodule φ c)
  · obtain ⟨τ, _, hτ⟩ := compactType_descends_of_occurs_corestrict φ hφ c σ ho
    have hm : letI := σ.action
        Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] B) (Fin σ.dim → ℂ) U) := by
      rw [← hτ]
      let _ := τ.action
      let _ := corestrictRationalComodule φ τ.action
      let : Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) U) :=
        hc τ.dim τ.action τ.simple
      exact Module.Finite.equiv (corestrictHomEquiv_of_injective φ hφ τ.action c)
    exact hm
  · apply Module.Finite.of_surjective
      (0 : ℂ →ₗ[ℂ] Hom ℂ (ℂ ⊗[ℝ] B) (Fin n → ℂ) U)
    intro f
    refine ⟨0, Hom.toLinearMap_injective ?_⟩
    have hf : f.toLinearMap = 0 := by
      by_contra hf
      exact ho ⟨f, hf⟩
    exact hf.symm

end ClassicalFPP
