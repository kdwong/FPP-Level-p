import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralCutSupport
import AlgebraicFPP.IntegralExchange
import AlgebraicFPP.IntegralTailSource

/-! Matching the two coordinates of each ordinary plane with its own
discrete parameter, including repeated contents and both orders of the rows. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 610000
set_option maxRecDepth 2400

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
  (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)

local notation "hr" => SectionFive.zeroLength_le α
local notation "ht" => retained_le β (zeroLength α) ε δ
local notation "R" => retainedDatum hβ hdim ν

/-- The same bijection labels the projected weight and the real parameter.
The odd-odd direction is an additional zero in the first coordinate. -/
def IntegralDatum.MatchedOn (D : IntegralDatum) {r t ε δ : ℕ}
    (u : Fin r ⊕ Fin t → ℝ) (v : FullIndex r t ε δ → ℝ) : Prop :=
  ∃ e : D.Index ≃ FullIndex r t ε δ,
    (∀ i, Sum.elim u (fun _ ↦ (0 : ℝ)) (e i) = D.contents i) ∧ D.Character (v ∘ e)

include hα hε hδ in
theorem match_first_order (v : FullIndex a b ε δ → ℝ)
    (h : RetainedSpectrum α β ε δ (R) v) :
    (R).MatchedOn (fun i ↦ IntegralCut.values α β ε δ (tailSlots (hr) (ht) i))
      (fun i ↦ v (tailCoordinates (hr) (ht) i)) := by
  obtain ⟨e,he,hv⟩ := IntegralDatum.SplitSpectrum.full h
    (retained_contents_sum hα hβ hε hδ hdim ν)
  refine ⟨e,fun i ↦ Eq.trans ?_ (he i),hv⟩
  cases e i <;> rfl

include hα hε hδ in
theorem match_second_order (v : FullIndex b a δ ε → ℝ) (w : FullIndex a b ε δ → ℝ)
    (hvw : ∀ i, v (swapIndex a b ε δ i) = w i)
    (h : RetainedSpectrum α β ε δ (R) w) :
    (R).MatchedOn (fun i ↦ IntegralCut.values β α δ ε (tailSlots (ht) (hr) i))
      (fun i ↦ v (tailCoordinates (ht) (hr) i)) := by
  obtain ⟨e,he,hv⟩ := IntegralDatum.SplitSpectrum.full h
    (retained_contents_sum hα hβ hε hδ hdim ν)
  let q := swapIndex (zeroLength α) (retainedRank β (zeroLength α) ε δ) ε δ
  refine ⟨e.trans q,fun i ↦ Eq.trans ?_ (he i),?_⟩
  · simp only [Equiv.trans_apply]
    rcases e i with (i|j)|z <;> rfl
  have heq : (fun i ↦ v (tailCoordinates (ht) (hr) i)) ∘ (e.trans q) =
      (w ∘ tailCoordinates (hr) (ht)) ∘ e := by
    funext i
    simp only [Equiv.trans_apply,Function.comp_apply]
    refine Eq.trans ?_ (hvw (tailCoordinates (hr) (ht) (e i)))
    rcases e i with (i|j)|z <;> rfl
  exact (congrArg (R).Character heq).mpr hv

#print axioms match_first_order
#print axioms match_second_order
end ClassicalFPP.SectionSix
