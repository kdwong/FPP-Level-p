import ClassicalFPP.RationalIsotypicEvaluation

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.CompactType

/-- A specified finite multiplicity space determines the dimension of
the rational isotypic subspace. -/
theorem isotypic_finite_finrank_of_multiplicityEquiv
    {A₀ V M : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (τ : CompactType A₀) (c : RationalRepresentation A₀ V)
    (hA : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (F : letI := τ.action; letI := c
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V ≃ₗ[ℂ] M) :
    FiniteDimensional ℂ (τ.isotypic c) ∧
      Module.finrank ℂ (τ.isotypic c) = Module.finrank ℂ M * τ.dim := by
  let _ := τ.action
  let _ := c
  let E := (TensorProduct.congr F (LinearEquiv.refl ℂ (Fin τ.dim → ℂ))).symm.trans
    (τ.multiplicityEvaluationEquiv c hA)
  refine ⟨Module.Finite.equiv E, E.finrank_eq.symm.trans ?_⟩
  rw [Module.finrank_tensorProduct]
  simp only [Module.finrank_pi, Fintype.card_fin]

end ClassicalFPP.CompactType
