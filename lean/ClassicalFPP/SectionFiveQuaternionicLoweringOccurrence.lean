import ClassicalFPP.SectionFiveQuaternionicWeightOccurrence

/-! Occurrence of the prescribed lowered quaternionic compact weight. -/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFive

/-- A strictly admissible lowering of the first-row weight occurs in the
tensor product of the original compact type with the defining representation,
with precisely the lowered highest weight. -/
theorem originalCompactType_lowering_weightedType_occurs
    {p q : ℕ} (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (α : Weight (p + 1)) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun j ↦ (α j : ℂ))))
    (i : Fin (p + 1))
    (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    letI := τ.action
    letI := quaternionicCompactDefiningRepresentation (p + 1)
    let ρ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
      (Fin τ.dim → ℂ) (Fin (p + 1 + (p + 1)) → ℂ)
    ∃ σ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)),
      σ.Occurs ρ ∧ OriginalCompactTypeHighest p σ
        (minusculeRowWeight (fun j ↦ (α j : ℂ)) +
          minusculeSignedWeight (Sum.inr i)) := by
  letI := τ.action
  letI := quaternionicCompactDefiningRepresentation (p + 1)
  let ρ := TauCeti.Comodule.tensor ℂ
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
    (Fin τ.dim → ℂ) (Fin (p + 1 + (p + 1)) → ℂ)
  obtain ⟨v, hv⟩ := hτ
  obtain ⟨t, ht⟩ := originalCompactType_lowering_tensor_highest τ α β hα hβ v hv i hshift hc
  exact originalCompactTensorHighest_weightedType_occurs p τ
    (minusculeRowWeight (fun j ↦ (α j : ℂ)) +
      minusculeSignedWeight (Sum.inr i)) t ht

end ClassicalFPP.SectionFive
