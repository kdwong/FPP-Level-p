import ClassicalFPP.SectionFiveQuaternionicSignedOccurrence
import ClassicalFPP.SectionFiveQuaternionicDefiningPointBlocks
import ClassicalFPP.RationalTensorOccurrenceTransport

/-! Signed highest-weight occurrences in block coordinates. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- A dominant nonnegative signed shift occurs after reindexing the
defining representation by its symplectic blocks. -/
theorem originalCompactType_signed_block_occurs
    {p : ℕ} (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (α : Weight (p + 1)) (hα : Antitone α)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun j ↦ (α j : ℂ))))
    (s : Fin (p + 1) ⊕ Fin (p + 1))
    (hs : Antitone (minusculeShift α s) ∧
      ∀ j, 0 ≤ minusculeShift α s j) :
    letI := τ.action
    letI := quaternionicCompactBlockDefining (p + 1)
    let c := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
      (Fin τ.dim → ℂ) (Fin (p + 1) ⊕ Fin (p + 1) → ℂ)
    ∃ σ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)),
      σ.Occurs c ∧ OriginalCompactTypeHighest p σ
        (minusculeRowWeight (fun j ↦ (α j : ℂ)) +
          minusculeSignedWeight s) := by
  letI := τ.action
  let D := quaternionicCompactDefiningRepresentation (p + 1)
  let B := quaternionicCompactBlockDefining (p + 1)
  letI := D
  obtain ⟨σ, hocc, hw⟩ :=
    originalCompactType_signed_weightedType_occurs τ α hα hτ s hs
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
