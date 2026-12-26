import ClassicalFPP.SectionSixExponentMultiplicity
import ClassicalFPP.SectionSixLemma63

/-! The retained infinitesimal character with its fixed coordinates restored. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b} (hα : Antitone α)
  (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
  (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)
  (v : FullIndex a b ε δ → ℝ)

local notation "datum" => retainedDatum hβ hdim ν
local notation "emb" => tailCoordinates (ε := ε) (δ := δ)
  (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ)

/-- The dictionary is used only for the nonzero differences from the
contents. Zero differences, the unmatched compact string, and the number
of real lines are consequences of the two actual rows. -/
def RetainedSpectrum (α : Weight a) (β : Weight b) (ε δ : ℕ)
    (R : IntegralDatum) (v : FullIndex a b ε δ → ℝ) : Prop :=
  R.SplitSpectrum (retainedContents α β ε δ) (v ∘ tailCoordinates
    (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ))

include hα hε hδ in
theorem matched_spectrum (h : RetainedSpectrum α β ε δ (datum) v) :
    (datum).d % 2 = (ε + δ) % 2 ∧
    (datum).InCoordinates (integralContents α β ε δ) v ∧
    ((datum).d = 0 → (datum).c % 2 = 1 → (∃ i, v ((emb) i) = 0) →
      ∃ j, (datum).x j = 0) := by
  obtain ⟨e, he, hx⟩ := IntegralDatum.SplitSpectrum.full h
    (retained_contents_sum hα hβ hε hδ hdim ν)
  refine ⟨?_, retained_inCoordinates hα hβ hdim e he hx, ?_⟩
  · have hpar := (retained_dimensions hβ hε hδ hdim ν).2.2.2.1
    omega
  · rintro hd hc ⟨i, hi⟩
    apply hx.splitZero _ hd hc
    intro _ _
    exact ⟨e.symm i, by simp only [Function.comp_apply, e.apply_symm_apply, hi]⟩

include hα hε hδ in
theorem split_zero_from_ambient (h : RetainedSpectrum α β ε δ (datum) v)
    (hc : ∀ i, integralContents α β ε δ i = 0)
    (hzero : ε = 1 → δ = 1 → ∃ i, v i = 0) : (datum).SplitZero := by
  intro hd ho
  obtain ⟨hsmall, hlarge, _⟩ := retained_dimensions hβ hε hδ hdim ν
  obtain ⟨i, hi⟩ := hzero (by omega) (by omega)
  obtain ⟨j, rfl⟩ := retained_of_zero hα hβ hdim i (hc i)
  exact (matched_spectrum hα hβ hε hδ hdim ν v h).2.2 hd ho ⟨j, hi⟩

end ClassicalFPP.SectionSix
