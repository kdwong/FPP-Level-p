import AlgebraicFPP.UnitaryLabelledCharacter
import ClassicalFPP.UnitaryBlockInduction

/-! The ordered blocks of the inducing character, including an arbitrary
common determinant translation. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (B : UnitaryBlockDatum p q)

/-- For a block of content c the inducing centre is c minus the
corresponding coefficient of the radical half-sum. Only the ordering
within individual general linear factors may be changed. -/
def InducingCharacter (u : ℝ) (ξ : Fin p ⊕ Fin q → ℂ) : Prop :=
  ∃ e : B.SplitSlot ≃ (Fin p ⊕ Fin q),
    (∀ i, Sum.elim B.topBlock B.bottomBlock (e i) = i.1) ∧
    ∀ i, ξ (e i) = (B.leviContent i.1 : ℂ) + (B.splitExponent i : ℂ) - (u : ℂ)

theorem inducingCharacter_of_real (u : ℝ) (ξ : Fin p ⊕ Fin q → ℂ)
    (hr : ∀ i, (ξ i).im = 0)
    (v : Fin p ⊕ Fin q → ℝ) (h : B.LabelledCharacter v)
    (he : ∀ e : B.SplitSlot ≃ (Fin p ⊕ Fin q),
      (∀ i, Sum.elim B.topBlock B.bottomBlock (e i) = i.1) →
      ∀ i, (ξ (e i)).re + B.rhoRadical i.1 + u = v (e i)) :
    B.InducingCharacter u ξ := by
  obtain ⟨e,hb,hv⟩ := h
  refine ⟨e,hb,fun i ↦ Complex.ext ?_ ?_⟩
  · simp only [leviContent,Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    linarith only [he e hb i,hv i]
  simp [hr]

end ClassicalFPP.UnitaryBlockDatum
