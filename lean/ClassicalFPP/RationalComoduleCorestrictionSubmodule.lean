import ClassicalFPP.InjectiveCorestriction

/-! Restriction of a rational invariant subspace along a coalgebra map. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

variable {C D U : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing D] [HopfAlgebra ℂ D]
  [AddCommGroup U] [Module ℂ U]

/-- Every subcomodule remains stable after its coaction is restricted
along a coalgebra morphism. Its underlying subspace is unchanged. -/
def corestrictSubcomodule (φ : C →ₗc[ℂ] D)
    (c : TauCeti.Comodule ℂ C U) (S : TauCeti.Subcomodule ℂ C U) :
    letI := corestrictRationalComodule φ c
    TauCeti.Subcomodule ℂ D U := by
  letI := c
  letI := corestrictRationalComodule φ c
  refine TauCeti.Subcomodule.ofSubmodule S.carrier ?_
  intro x hx
  obtain ⟨t, ht⟩ := S.coact_mem hx
  refine ⟨TensorProduct.map LinearMap.id φ.toLinearMap t, ?_⟩
  change TensorProduct.map S.carrier.subtype LinearMap.id
      (TensorProduct.map LinearMap.id φ.toLinearMap t) =
    TensorProduct.map LinearMap.id φ.toLinearMap (c.coact x)
  rw [← ht]
  rw [TensorProduct.map_map]
  rw [TensorProduct.map_map]
  rfl

theorem corestrictSubcomodule_toSubmodule (φ : C →ₗc[ℂ] D)
    (c : TauCeti.Comodule ℂ C U) (S : TauCeti.Subcomodule ℂ C U) :
    letI := corestrictRationalComodule φ c
    (corestrictSubcomodule φ c S).toSubmodule = S.toSubmodule := rfl

/-- The rational coaction obtained by two successive restrictions agrees
with restriction along the composite coordinate morphism. -/
theorem corestrictRationalComodule_comp
    {E : Type*} [CommRing E] [HopfAlgebra ℂ E]
    (φ : C →ₐc[ℂ] D) (ψ : D →ₐc[ℂ] E)
    (c : TauCeti.Comodule ℂ C U) :
    corestrictRationalComodule ψ.toCoalgHom
        (corestrictRationalComodule φ.toCoalgHom c) =
      corestrictRationalComodule (ψ.comp φ).toCoalgHom c := by
  apply TauCeti.Comodule.ext
  letI := c
  exact (corestrictCoact_comp φ.toCoalgHom ψ.toCoalgHom).symm

/-- Transport of an invariant subspace across equality of rational
coactions preserves its underlying linear subspace. -/
def transportSubcomodule (c d : TauCeti.Comodule ℂ D U) (h : c = d)
    (S : letI := c; TauCeti.Subcomodule ℂ D U) :
    letI := d; TauCeti.Subcomodule ℂ D U := by
  cases h
  exact S

theorem transportSubcomodule_toSubmodule (c d : TauCeti.Comodule ℂ D U)
    (h : c = d) (S : letI := c; TauCeti.Subcomodule ℂ D U) :
    letI := d
    (transportSubcomodule c d h S).toSubmodule = (letI := c; S.toSubmodule) := by
  cases h
  rfl

end ClassicalFPP
