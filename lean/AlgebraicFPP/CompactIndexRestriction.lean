import ClassicalFPP.SectionNineIndex
import ClassicalFPP.SeparatingPointRestriction

noncomputable section
open Representation Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ClassicalFPP.SectionNine
open RationalComodule

variable {B V K L : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [Group K] [Group L]
    (ε : K →* WithConv (B →ₐ[ℂ] ℂ)) (δ : L →* WithConv (B →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hδ : SeparatingPointFamily fun l ↦ (δ l).ofConv)
    {m : ℕ}
include hε hδ
/-- The negative index on a rational multiplicity space is unchanged
when it is calculated using any group of points separating the functions
in the coordinate algebra. -/
theorem negative_index_restrict (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (c : TauCeti.Comodule ℂ B (Fin m → ℂ)) (d : TauCeti.Comodule ℂ B V) (r : ℕ) :
    NegativeIndexAtLeast H ((pointRepresentation d).comp ε) ((pointRepresentation c).comp ε) r ↔
    NegativeIndexAtLeast H ((pointRepresentation d).comp δ) ((pointRepresentation c).comp δ) r := by
  letI := c
  letI := d
  let e := (restrictionHomEquiv ε hε c d).symm.trans (restrictionHomEquiv δ hδ c d)
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨e.toLinearMap.comp f, hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨e.symm.toLinearMap.comp f, hf⟩

end ClassicalFPP.SectionNine
