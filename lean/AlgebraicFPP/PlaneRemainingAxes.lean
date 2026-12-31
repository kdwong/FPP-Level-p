import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedLines

/-! Dimension of the space left after removing the hyperbolic pairs. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairedLines
variable {ι J : Type} [Fintype J] [DecidableEq J] (R : PairedLines ι J)


abbrev Remaining := {j : J // (∀ p, R.u p ≠ j) ∧ (∀ p, R.v p ≠ j)}

def put : (ι ⊕ ι) ⊕ R.Remaining → J
  | .inl (.inl i) => R.u i
  | .inl (.inr i) => R.v i
  | .inr j => j.val

omit [Fintype J] [DecidableEq J] in
theorem put_bijective : Function.Bijective R.put := by
  constructor
  · rintro ((i|i)|i) ((j|j)|j) h
    · rw [R.u.injective h]
    · exact (R.disjoint i j h).elim
    · exact (j.property.1 i h).elim
    · exact (R.disjoint j i h.symm).elim
    · rw [R.v.injective h]
    · exact (j.property.2 i h).elim
    · exact (i.property.1 j h.symm).elim
    · exact (i.property.2 j h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro j
    by_cases h : ∃ i, R.u i = j
    · obtain ⟨i,rfl⟩ := h
      exact ⟨.inl (.inl i),rfl⟩
    by_cases h' : ∃ i, R.v i = j
    · obtain ⟨i,rfl⟩ := h'
      exact ⟨.inl (.inr i),rfl⟩
    exact ⟨.inr ⟨j,not_exists.mp h,not_exists.mp h'⟩,rfl⟩

theorem remaining_card [Fintype ι] :
    Fintype.card J = Fintype.card ι + Fintype.card ι + Fintype.card R.Remaining := by
  simpa only [Fintype.card_sum] using
    (Fintype.card_congr (Equiv.ofBijective R.put R.put_bijective)).symm

#print axioms remaining_card
end PairedLines
end ClassicalFPP.OrdinaryGrading
