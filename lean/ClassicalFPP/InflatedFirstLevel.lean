import ClassicalFPP.InflatedCompactWeightData
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.ProductRationalFirstLevel

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g}
  (φ : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B)) (hφ : Function.Injective φ)
  (e : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (he : ∀ T, (tangentFunctional (ℂ ⊗[ℝ] B) T).comp φ.toCoalgHom.toLinearMap =
    tangentFunctional (ℂ ⊗[ℝ] A) (e T))
  (D : CompactWeightData P)
  {U : Type*} [AddCommGroup U] [Module ℂ U]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Inflation preserves and reflects lowest compact types, including every tie. -/
theorem isLowest_inflatedCompactType_iff (c : RationalRepresentation A U) (τ : CompactType A) :
    (inflatedCompactWeightData φ hφ e he D).IsLowest
      (corestrictRationalComodule φ.toCoalgHom c) (corestrictCompactType φ.toCoalgHom hφ τ) ↔
      D.IsLowest c τ := by
  constructor
  · rintro ⟨hτ, μ, hμ, hmin⟩
    refine ⟨(compactType_occurs_corestrict_iff φ.toCoalgHom hφ τ c).mp hτ, μ,
      (isHighestWeight_inflatedCompactType_iff φ hφ e he D τ μ).mp hμ, ?_⟩
    intro σ ν hσ hν
    exact hmin (corestrictCompactType φ.toCoalgHom hφ σ) ν
      ((compactType_occurs_corestrict_iff φ.toCoalgHom hφ σ c).mpr hσ)
      ((isHighestWeight_inflatedCompactType_iff φ hφ e he D σ ν).mpr hν)
  · rintro ⟨hτ, μ, hμ, hmin⟩
    refine ⟨(compactType_occurs_corestrict_iff φ.toCoalgHom hφ τ c).mpr hτ, μ,
      (isHighestWeight_inflatedCompactType_iff φ hφ e he D τ μ).mpr hμ, ?_⟩
    intro σ ν hσ hν
    obtain ⟨σ, hσdown, rfl⟩ := compactType_descends_of_occurs_corestrict φ.toCoalgHom hφ c σ hσ
    exact hmin σ ν hσdown ((isHighestWeight_inflatedCompactType_iff φ hφ e he D σ ν).mp hν)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The tensor constituents defining noncompact neighbors are unchanged. -/
theorem isNeighbor_inflatedCompactType_iff (τ σ : CompactType A) :
    (inflatedCompactWeightData φ hφ e he D).IsNeighbor
      (corestrictCompactType φ.toCoalgHom hφ τ) (corestrictCompactType φ.toCoalgHom hφ σ) ↔
      D.IsNeighbor τ σ := by
  let _ := P.adjoint
  let _ := corestrictRationalComodule φ.toCoalgHom P.adjoint
  change (corestrictCompactType φ.toCoalgHom hφ σ).Occurs
      (letI := corestrictRationalComodule φ.toCoalgHom τ.action
       letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) D.noncompact :=
         (inflatedCompactWeightData φ hφ e he D).noncompact.instComodule
       tensor ℂ (ℂ ⊗[ℝ] B) (Fin τ.dim → ℂ) D.noncompact) ↔
    σ.Occurs (letI := τ.action; letI := D.noncompact.instComodule
      tensor ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) D.noncompact)
  rw [inflatedCompactWeightData_noncompact_action φ hφ e he D]
  exact compactType_occurs_tensor_corestrict_iff φ hφ σ τ.action D.noncompact.instComodule

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Inflation preserves the original first level, with full isotypic spaces
and all lowest compact types. -/
theorem rationalFirstNoncompactLevel_corestrict_eq (c : RationalRepresentation A U) :
    rationalFirstNoncompactLevel (inflatedCompactWeightData φ hφ e he D)
      (corestrictRationalComodule φ.toCoalgHom c) = rationalFirstNoncompactLevel D c := by
  classical
  apply le_antisymm
  · refine iSup_le fun σ => iSup_le fun ⟨τ, hτ, hrel⟩ => ?_
    by_cases hσ : σ.Occurs (corestrictRationalComodule φ.toCoalgHom c)
    · obtain ⟨σ, _, rfl⟩ := compactType_descends_of_occurs_corestrict φ.toCoalgHom hφ c σ hσ
      rw [compactType_isotypic_corestrict_eq φ.toCoalgHom hφ σ c]
      rcases hrel with rfl | hn
      · exact le_iSup_of_le σ (le_iSup_of_le
          ⟨σ, (isLowest_inflatedCompactType_iff φ hφ e he D c σ).mp hτ, Or.inl rfl⟩ le_rfl)
      · obtain ⟨τ, _, rfl⟩ := compactType_descends_of_occurs_corestrict φ.toCoalgHom hφ c τ hτ.1
        exact le_iSup_of_le σ (le_iSup_of_le
          ⟨τ, (isLowest_inflatedCompactType_iff φ hφ e he D c τ).mp hτ,
            Or.inr ((isNeighbor_inflatedCompactType_iff φ hφ e he D τ σ).mp hn)⟩ le_rfl)
    · rw [σ.isotypic_eq_bot_of_absent _ hσ]
      exact bot_le
  · refine iSup_le fun σ => iSup_le fun ⟨τ, hτ, hrel⟩ => ?_
    rw [← compactType_isotypic_corestrict_eq φ.toCoalgHom hφ σ c]
    refine le_iSup_of_le (corestrictCompactType φ.toCoalgHom hφ σ) (le_iSup_of_le
      ⟨corestrictCompactType φ.toCoalgHom hφ τ,
        (isLowest_inflatedCompactType_iff φ hφ e he D c τ).mpr hτ, ?_⟩ le_rfl)
    rcases hrel with rfl | hn
    · exact Or.inl rfl
    · exact Or.inr ((isNeighbor_inflatedCompactType_iff φ hφ e he D τ σ).mpr hn)

end ClassicalFPP
