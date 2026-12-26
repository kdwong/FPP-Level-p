import ClassicalFPP.SectionFiveQuaternionicLoweringOccurrence
import ClassicalFPP.SectionFiveQuaternionicDefiningPointBlocks
import ClassicalFPP.RationalTensorOccurrenceTransport

/-! Lowering occurrences in block-indexed defining representations. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- A dominant lowering above content one occurs after the defining
representation is reindexed by its two symplectic blocks. -/
theorem originalCompactType_lowering_block_occurs
    {p q : ℕ} (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (α : Weight (p + 1)) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun j ↦ (α j : ℂ))))
    (i : Fin (p + 1))
    (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    letI := τ.action
    letI := quaternionicCompactBlockDefining (p + 1)
    let c := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
      (Fin τ.dim → ℂ) (Fin (p + 1) ⊕ Fin (p + 1) → ℂ)
    ∃ σ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)),
      σ.Occurs c ∧ OriginalCompactTypeHighest p σ
        (minusculeRowWeight (fun j ↦ (α j : ℂ)) +
          minusculeSignedWeight (Sum.inr i)) := by
  letI := τ.action
  let D := quaternionicCompactDefiningRepresentation (p + 1)
  let B := quaternionicCompactBlockDefining (p + 1)
  letI := D
  obtain ⟨σ, hocc, hw⟩ :=
    originalCompactType_lowering_weightedType_occurs τ α β hα hβ hτ i hshift hc
  let e : (Fin (p + 1) ⊕ Fin (p + 1) → ℂ) ≃ₗ[ℂ]
      (Fin ((p + 1) + (p + 1)) → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).symm
  let F : letI := B; letI := D;
      Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
        (Fin (p + 1) ⊕ Fin (p + 1) → ℂ)
        (Fin ((p + 1) + (p + 1)) → ℂ) :=
    transportHom D e
  have hF : Function.Bijective F := by
    change Function.Bijective e.toLinearMap
    exact e.bijective
  letI := B
  have hb : σ.Occurs (TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
      (Fin τ.dim → ℂ) (Fin (p + 1) ⊕ Fin (p + 1) → ℂ)) :=
    (compactType_occurs_tensor_bijective_right_iff τ.action B D F hF σ).mpr hocc
  exact ⟨σ, hb, hw⟩

end ClassicalFPP.SectionFive
