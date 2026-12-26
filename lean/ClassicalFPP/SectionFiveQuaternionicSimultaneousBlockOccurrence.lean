import ClassicalFPP.SectionFiveQuaternionicBlockOccurrence
import ClassicalFPP.SectionFiveQuaternionicProductOccurrence

/-! Simultaneous lowerings in the original block-indexed compact factors. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- Dominant lowerings above content one in both rows occur in the
block-indexed rational representation of the compact product. -/
theorem originalQuaternionic_simultaneous_block_occurrence
    {p q : ℕ}
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (α : Weight (p + 1)) (β : Weight (q + 1))
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun i ↦ (α i : ℂ))))
    (hη : OriginalCompactTypeHighest q η
      (minusculeRowWeight (fun j ↦ (β j : ℂ))))
    (i : Fin (p + 1)) (j : Fin (q + 1))
    (hi : Antitone (fun k ↦ (α k : ℤ) - if k = i then 1 else 0))
    (hj : Antitone (fun k ↦ (β k : ℤ) - if k = j then 1 else 0))
    (hci : 1 < content (sites α β) (site α i))
    (hcj : 1 < content (sites α β) (site β j)) :
    letI := τ.action
    letI := η.action
    letI := quaternionicCompactBlockDefining (p + 1)
    letI := quaternionicCompactBlockDefining (q + 1)
    let d₁ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
      (Fin τ.dim → ℂ) (Fin (p + 1) ⊕ Fin (p + 1) → ℂ)
    let d₂ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (q + 1))
      (Fin η.dim → ℂ) (Fin (q + 1) ⊕ Fin (q + 1) → ℂ)
    ∃ σ₁ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)),
      ∃ σ₂ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)),
        σ₁.Occurs d₁ ∧ σ₂.Occurs d₂ ∧
        OriginalCompactTypeHighest p σ₁
          (minusculeRowWeight (fun k ↦ (α k : ℂ)) +
            minusculeSignedWeight (Sum.inr i)) ∧
        OriginalCompactTypeHighest q σ₂
          (minusculeRowWeight (fun k ↦ (β k : ℂ)) +
            minusculeSignedWeight (Sum.inr j)) ∧
        ∃ θ : CompactType
            (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)),
          θ.Occurs (productRationalTensor d₁ d₂) := by
  letI := τ.action
  letI := η.action
  letI := quaternionicCompactBlockDefining (p + 1)
  letI := quaternionicCompactBlockDefining (q + 1)
  let d₁ := TauCeti.Comodule.tensor ℂ
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
    (Fin τ.dim → ℂ) (Fin (p + 1) ⊕ Fin (p + 1) → ℂ)
  let d₂ := TauCeti.Comodule.tensor ℂ
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (q + 1))
    (Fin η.dim → ℂ) (Fin (q + 1) ⊕ Fin (q + 1) → ℂ)
  obtain ⟨σ₁, ho₁, hw₁⟩ :=
    originalCompactType_lowering_block_occurs τ α β hα hβ hτ i hi hci
  have hcj' : 1 < content (sites β α) (site β j) := by
    simpa only [sites, add_comm] using hcj
  obtain ⟨σ₂, ho₂, hw₂⟩ :=
    originalCompactType_lowering_block_occurs η β α hβ hα hη j hj hcj'
  exact ⟨σ₁, σ₂, ho₁, ho₂, hw₁, hw₂,
    originalQuaternionic_product_occurrence σ₁ σ₂ d₁ d₂ ho₁ ho₂⟩

end ClassicalFPP.SectionFive
