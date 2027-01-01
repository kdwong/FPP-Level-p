import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralRetainedCut
import ClassicalFPP.SectionSixMatchedSpectrum

/-! The two orders of the integral rows and the smallest possible residual rank. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionSix
namespace IntegralCut

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
    (ha : Antitone α) (hb : Antitone β)
    (hd : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)


def Supports (α : Weight a) (β : Weight b) (ε δ r t : ℕ) : Prop :=
  ∃ u : ℝ → ℝ, Monotone u ∧ (∀ x, u (-x) = -u x) ∧
    (∀ i, u (rowContent α β ε δ 0 i) = 0 ↔ a - r ≤ i.val) ∧
    (∀ i, u (rowContent β α δ ε 0 i) = 0 ↔ b - t ≤ i.val)

include ha hb hd in
theorem supports_left :
    Supports α β ε δ (zeroLength α) (retainedRank β (zeroLength α) ε δ) :=
  ⟨_,monotone,odd,first ha hb hd,second ha hb hd⟩

include ha hb hd in
theorem supports_right :
    Supports β α δ ε (retainedRank β (zeroLength α) ε δ) (zeroLength α) :=
  ⟨_,monotone,odd,second ha hb hd,first ha hb hd⟩

variable {r t : ℕ}

def values (α : Weight a) (β : Weight b) (ε δ : ℕ) : Fin a ⊕ Fin b → ℝ :=
  Sum.elim (rowContent α β ε δ 0) (rowContent β α δ ε 0)

theorem Supports.proper (h : Supports α β ε δ r t) (hp : r < a ∨ t < b) :
    ∃ u : ℝ → ℝ, Monotone u ∧ (∀ x, u (-x) = -u x) ∧
      (∃ i, u (values α β ε δ i) ≠ 0) ∧
      (∀ i, u (rowContent α β ε δ 0 i) = 0 ↔ a - r ≤ i.val) ∧
      (∀ i, u (rowContent β α δ ε 0 i) = 0 ↔ b - t ≤ i.val) := by
  obtain ⟨u,m,o,hx,hy⟩ := h
  refine ⟨u,m,o,?_,hx,hy⟩
  rcases hp with hp|hp
  · let i : Fin a := ⟨0, by omega⟩
    exact ⟨.inl i,fun hz ↦ (Nat.not_le.mpr (Nat.sub_pos_of_lt hp)) ((hx i).mp hz)⟩
  let j : Fin b := ⟨0, by omega⟩
  exact ⟨.inr j,fun hz ↦ (Nat.not_le.mpr (Nat.sub_pos_of_lt hp)) ((hy j).mp hz)⟩

theorem Supports.nonzero (h : Supports α β ε δ r t) (hp : r < a ∨ t < b) :
    ¬ ∀ i, integralContents α β ε δ i = 0 := by
  obtain ⟨u,_,o,⟨i,hi⟩,_⟩ := h.proper hp
  intro h
  apply hi
  rw [show values α β ε δ i = 0 from h (.inl i)]
  have hh := o 0
  rw [neg_zero] at hh
  linarith

end IntegralCut

namespace IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)}

theorem Admissible.large_enough (h : R.Admissible I) : 2 < (R.c + R.d) + R.c := by
  obtain ⟨i,hi⟩ := h.nonempty
  have hc : 0 < R.c := by have := i.isLt; unfold c; omega
  by_contra! hn
  obtain ⟨j,hj,_⟩ := h.fixed_zero (by omega) (by omega)
  have he : i = j := Fin.ext (by have := i.isLt; have := j.isLt; unfold c at hn; omega)
  exact hj (he ▸ hi)

end IntegralDatum

#print axioms IntegralCut.Supports.proper
#print axioms IntegralDatum.Admissible.large_enough
end ClassicalFPP.SectionSix
