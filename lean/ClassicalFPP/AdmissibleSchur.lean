import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.PairCategory
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.CompactTypeExistence
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.CompactType

variable {A₀ V W : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Rational maps preserve full isotypic spaces. -/
theorem map_isotypic_le (τ : CompactType A₀)
    (c : RationalRepresentation A₀ V) (d : RationalRepresentation A₀ W)
    (f : letI := c; letI := d; TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) V W) :
    (τ.isotypic c).map f.toLinearMap ≤ τ.isotypic d := by
  let := τ.action
  let := c
  let := d
  apply Submodule.map_le_iff_le_comap.mpr
  change (⨆ g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V,
    LinearMap.range g.toLinearMap) ≤ (τ.isotypic d).comap f.toLinearMap
  refine iSup_le fun g ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact (le_iSup (fun g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) W ↦
    LinearMap.range g.toLinearMap) (f.comp g)) ⟨v, rfl⟩

end ClassicalFPP.CompactType
