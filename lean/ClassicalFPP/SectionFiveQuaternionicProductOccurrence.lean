import ClassicalFPP.SectionFiveQuaternionicLoweringOccurrence
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.ProductRationalOccurrences

/-! Occurrence of compact product types from the two rational factors. -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- If irreducible rational compact types occur in the two factors, their
external tensor product occurs as a compact type of the original product. -/
theorem originalQuaternionic_product_occurrence {p q : ℕ}
    (τ : CompactType (quaternionicCompactCoordinateAlgebra p))
    (σ : CompactType (quaternionicCompactCoordinateAlgebra q))
    {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    (d₁ : RationalRepresentation (quaternionicCompactCoordinateAlgebra p) U)
    (d₂ : RationalRepresentation (quaternionicCompactCoordinateAlgebra q) V)
    (hτ : τ.Occurs d₁) (hσ : σ.Occurs d₂) :
    ∃ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p q),
      θ.Occurs (productRationalTensor d₁ d₂) := by
  let B₁ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra p
  let B₂ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra q
  let ε₁ : WithConv (B₁ →ₐ[ℂ] ℂ) →* WithConv (B₁ →ₐ[ℂ] ℂ) := MonoidHom.id _
  let ε₂ : WithConv (B₂ →ₐ[ℂ] ℂ) →* WithConv (B₂ →ₐ[ℂ] ℂ) := MonoidHom.id _
  have h₁ : SeparatingPointFamily (fun k : WithConv (B₁ →ₐ[ℂ] ℂ) ↦ (ε₁ k).ofConv) := by
    intro a b h
    exact quaternionicCompactAlgebraicPointsSeparate p a b (fun f ↦ h (WithConv.toConv f))
  have h₂ : SeparatingPointFamily (fun k : WithConv (B₂ →ₐ[ℂ] ℂ) ↦ (ε₂ k).ofConv) := by
    intro a b h
    exact quaternionicCompactAlgebraicPointsSeparate q a b (fun f ↦ h (WithConv.toConv f))
  obtain ⟨θ, F, hF⟩ :=
    exists_productCompactType_rational_tensor_isomorphism
      (A₁ := quaternionicCompactCoordinateAlgebra p)
      (A₂ := quaternionicCompactCoordinateAlgebra q)
      (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ))
      ε₁ ε₂ h₁ h₂ τ σ
  refine ⟨θ, ?_⟩
  exact (occurs_productRationalTensor_iff
    (A₁ := quaternionicCompactCoordinateAlgebra p)
    (A₂ := quaternionicCompactCoordinateAlgebra q)
    (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ))
    ε₁ ε₂ h₁ h₂ τ σ θ F hF d₁ d₂).mpr ⟨hτ, hσ⟩

/-- A dominant lowering of the first row at content greater than one,
combined with any occurring compact type of the second row, occurs in
the rational product tensor representation. -/
theorem originalQuaternionic_lowering_product_occurrence {p q : ℕ}
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra q))
    (α : Weight (p + 1)) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun j ↦ (α j : ℂ))))
    (i : Fin (p + 1))
    (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site α i))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d₂ : RationalRepresentation (quaternionicCompactCoordinateAlgebra q) V)
    (hη : η.Occurs d₂) :
    letI := τ.action
    letI := quaternionicCompactDefiningRepresentation (p + 1)
    let d₁ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
      (Fin τ.dim → ℂ) (Fin (p + 1 + (p + 1)) → ℂ)
    ∃ σ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)),
      OriginalCompactTypeHighest p σ
        (minusculeRowWeight (fun j ↦ (α j : ℂ)) +
          minusculeSignedWeight (Sum.inr i)) ∧
      σ.Occurs d₁ ∧
      ∃ θ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) q),
        θ.Occurs (productRationalTensor d₁ d₂) := by
  letI := τ.action
  letI := quaternionicCompactDefiningRepresentation (p + 1)
  let d₁ := TauCeti.Comodule.tensor ℂ
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
    (Fin τ.dim → ℂ) (Fin (p + 1 + (p + 1)) → ℂ)
  obtain ⟨σ, hs, hw⟩ :=
    originalCompactType_lowering_weightedType_occurs τ α β hα hβ hτ i hshift hc
  exact ⟨σ, hw, hs, originalQuaternionic_product_occurrence σ η d₁ d₂ hs hη⟩

/-- A dominant lowering of the second row at content greater than one,
combined with any occurring compact type of the first row, occurs in the
rational product tensor representation. -/
theorem originalQuaternionic_second_lowering_product_occurrence {p q : ℕ}
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra p))
    (β : Weight (q + 1)) (α : Weight p)
    (hβ : Antitone β) (hα : Antitone α)
    (hτ : OriginalCompactTypeHighest q τ
      (minusculeRowWeight (fun j ↦ (β j : ℂ))))
    (i : Fin (q + 1))
    (hshift : Antitone (fun j ↦ (β j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site β i))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d₁ : RationalRepresentation (quaternionicCompactCoordinateAlgebra p) V)
    (hη : η.Occurs d₁) :
    letI := τ.action
    letI := quaternionicCompactDefiningRepresentation (q + 1)
    let d₂ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (q + 1))
      (Fin τ.dim → ℂ) (Fin (q + 1 + (q + 1)) → ℂ)
    ∃ σ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)),
      OriginalCompactTypeHighest q σ
        (minusculeRowWeight (fun j ↦ (β j : ℂ)) +
          minusculeSignedWeight (Sum.inr i)) ∧
      σ.Occurs d₂ ∧
      ∃ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p (q + 1)),
        θ.Occurs (productRationalTensor d₁ d₂) := by
  letI := τ.action
  letI := quaternionicCompactDefiningRepresentation (q + 1)
  let d₂ := TauCeti.Comodule.tensor ℂ
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (q + 1))
    (Fin τ.dim → ℂ) (Fin (q + 1 + (q + 1)) → ℂ)
  have hc' : 1 < content (sites β α) (site β i) := by
    simpa only [sites, add_comm] using hc
  obtain ⟨σ, hs, hw⟩ :=
    originalCompactType_lowering_weightedType_occurs τ β α hβ hα hτ i hshift hc'
  exact ⟨σ, hw, hs, originalQuaternionic_product_occurrence η σ d₁ d₂ hη hs⟩

end ClassicalFPP.SectionFive
