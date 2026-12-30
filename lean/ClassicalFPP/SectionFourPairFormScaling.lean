import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.PairFormScaling

noncomputable section
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

section Embedding

universe u

variable {U V : Type u} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

/-- A positive target of a bottom-layer embedding makes the source
positive after multiplication by its common real comparison scalar. -/
theorem bottomLayerFormEmbedding_positive_scale
    {b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ} {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    {r : ℝ} {S : Submodule ℂ U} {T : Submodule ℂ V}
    (e : BottomLayerFormEmbedding b H r S T)
    (hpos : ∀ v : T, v ≠ 0 → 0 < (H v v).re) :
    ∀ v : S, v ≠ 0 → 0 < (((r : ℂ) • b) v v).re := by
  intro v hv
  have he : e.map v ≠ 0 := fun hz ↦ hv (e.injective (hz.trans (map_zero e.map).symm))
  have hp := hpos (e.map v) he
  rw [e.form_eq] at hp
  exact hp

end Embedding

end ClassicalFPP.SectionFour
