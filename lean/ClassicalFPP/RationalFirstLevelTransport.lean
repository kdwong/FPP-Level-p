import ClassicalFPP.ProductRationalFirstLevel
import ClassicalFPP.AdmissibleSchur
import TauCeti.Algebra.Coalgebra.Comodule.Cat

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} {U V : Type u}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private theorem occurs_of_rational_injective
    (c : RationalRepresentation A U) (d : RationalRepresentation A V)
    (F : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V)
    (hF : Function.Injective F) (τ : CompactType A) : τ.Occurs c → τ.Occurs d := by
  let _ := c
  let _ := d
  let _ := τ.action
  rintro ⟨f, hf⟩
  refine ⟨F.comp f, fun hz => hf ?_⟩
  exact LinearMap.ext fun u => hF ((LinearMap.congr_fun hz u).trans (map_zero F).symm)

/-- A rational isomorphism preserves and reflects occurrence of every compact type. -/
theorem compactType_occurs_iff_of_bijectiveRationalHom
    (c : RationalRepresentation A U) (d : RationalRepresentation A V)
    (F : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V)
    (hF : Function.Bijective F) (τ : CompactType A) : τ.Occurs c ↔ τ.Occurs d := by
  let _ := c
  let _ := d
  let E := LinearEquiv.ofBijective F.toLinearMap hF
  let I := TauCeti.ComoduleCat.isoOfLinearEquiv (R := ℂ) (C := ℂ ⊗[ℝ] A)
    (M := TauCeti.ComoduleCat.of ℂ (ℂ ⊗[ℝ] A) U)
    (N := TauCeti.ComoduleCat.of ℂ (ℂ ⊗[ℝ] A) V) E F.map_coact
  exact ⟨occurs_of_rational_injective c d F hF.1 τ,
    occurs_of_rational_injective d c I.inv E.symm.injective τ⟩

/-- The original lowest-type predicate is invariant under a rational isomorphism. -/
theorem isLowest_iff_of_bijectiveRationalHom (D : CompactWeightData P)
    (c : RationalRepresentation A U) (d : RationalRepresentation A V)
    (F : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V)
    (hF : Function.Bijective F) (τ : CompactType A) : D.IsLowest c τ ↔ D.IsLowest d τ := by
  have ho := compactType_occurs_iff_of_bijectiveRationalHom c d F hF
  constructor
  · rintro ⟨hτ, μ, hμ, hm⟩
    exact ⟨(ho τ).mp hτ, μ, hμ, fun σ ν hσ hν => hm σ ν ((ho σ).mpr hσ) hν⟩
  · rintro ⟨hτ, μ, hμ, hm⟩
    exact ⟨(ho τ).mpr hτ, μ, hμ, fun σ ν hσ hν => hm σ ν ((ho σ).mp hσ) hν⟩

/-- A rational isomorphism carries the full original first noncompact level
into that of the isomorphic representation. -/
theorem map_rationalFirstNoncompactLevel_le (D : CompactWeightData P)
    (c : RationalRepresentation A U) (d : RationalRepresentation A V)
    (F : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V)
    (hF : Function.Bijective F) :
    (rationalFirstNoncompactLevel D c).map F.toLinearMap ≤ rationalFirstNoncompactLevel D d := by
  apply Submodule.map_le_iff_le_comap.mpr
  refine iSup_le fun σ => iSup_le fun ⟨τ, hτ, hrel⟩ => ?_
  intro u hu
  have hsub : σ.isotypic d ≤ rationalFirstNoncompactLevel D d :=
    le_iSup_of_le σ (le_iSup_of_le
      ⟨τ, (isLowest_iff_of_bijectiveRationalHom D c d F hF τ).mp hτ, hrel⟩ le_rfl)
  exact hsub (σ.map_isotypic_le c d F ⟨u, hu, rfl⟩)

/-- Opposite signs on the first level pass through a rational isomorphism
that identifies the diagonal values of the forms. -/
theorem indefinite_rationalFirstNoncompactLevel_of_bijectiveRationalHom
    (D : CompactWeightData P) (c : RationalRepresentation A U) (d : RationalRepresentation A V)
    (F : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V) (hF : Function.Bijective F)
    (f : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (q : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hform : ∀ u, q (F u) (F u) = f u u)
    (hf : IndefiniteOn f (rationalFirstNoncompactLevel D c)) :
    IndefiniteOn q (rationalFirstNoncompactLevel D d) := by
  have hm := map_rationalFirstNoncompactLevel_le D c d F hF
  obtain ⟨u, hu, v, hv, hp, hn⟩ := hf
  exact ⟨F u, hm ⟨u, hu, rfl⟩, F v, hm ⟨v, hv, rfl⟩,
    by simpa only [hform] using hp, by simpa only [hform] using hn⟩

end ClassicalFPP
