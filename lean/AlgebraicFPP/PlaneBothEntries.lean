import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneHighestRows
import AlgebraicFPP.PlaneProductWeight
import AlgebraicFPP.SpinPlanePosition
import AlgebraicFPP.PlaneSignedAxes
import ClassicalFPP.SectionSevenAmbient

/-! Doubled compact coordinates before and after the increase in Lemma 7.3. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix TwoRows CompactPlane
variable {a b : ℕ} {α : Weight a} {β : Weight b}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  (C : Cut α β) (E : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)

theorem Cut.initial_entries :
    (∀ i, 2 * C.initial E.dualBasis (E (.inl i)) = topValue C.degree i) ∧
    (∀ i, C.initial E.dualBasis (E (.inr i)) = 1/2) := by
  constructor
  · intro i
    have he := spin_rows_repr E.dualBasis (tailWeight α C.size) 0 (.inl i)
    rw [Basis.dualBasis_repr] at he
    rw [Cut.initial,he]
    simp [topValue,highestRow,Cut.degree,tailWeight,SectionFive.tailWeight]
    ring
  intro i
  have he := spin_rows_repr E.dualBasis (tailWeight α C.size) 0 (.inr i)
  rw [Basis.dualBasis_repr] at he
  simpa [Cut.initial] using he

theorem Cut.raised_entries (j : Fin (rank α β)) :
    (∀ i, 2 * C.raised E.dualBasis j (E (.inl i)) = topValue (increment C.degree j) i) ∧
    (∀ i, C.raised E.dualBasis j (E (.inr i)) = 1/2) := by
  have he : C.raised E.dualBasis j = C.initial E.dualBasis + E.dualBasis (.inl j) :=
    raised_spin_weight E.dualBasis (tailWeight α C.size) 0 j
  rw [he]
  constructor
  · intro i
    rw [LinearMap.add_apply,mul_add,(C.initial_entries E).1]
    by_cases hi : i = j
    · subst i
      simp [topValue,highestRow,increment]
      ring
    simp [topValue,highestRow,increment,hi,Ne.symm hi]
  intro i
  rw [LinearMap.add_apply,(C.initial_entries E).2]
  simp

end ClassicalFPP.SectionSeven
