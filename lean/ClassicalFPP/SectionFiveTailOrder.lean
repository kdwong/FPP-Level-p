import ClassicalFPP.SectionFiveQuaternionicRetainedAmbientNeighbor
import ClassicalFPP.SectionFiveQuaternionicSignedDominance
import ClassicalFPP.SectionFiveQuaternionicContentGrading

/-! The order of the two compact rows may differ from the order of the factors of the original group. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive

/-- The first ordered row has at least as many terminal zeros as the second. -/
inductive TailOrder {p q : ℕ} (α : Weight p) (β : Weight q) :
    {u v : ℕ} → Weight u → Weight v → Type
  | left (h : zeroLength β ≤ zeroLength α) : TailOrder α β α β
  | right (h : zeroLength α ≤ zeroLength β) : TailOrder α β β α

namespace TailOrder

variable {p q u v : ℕ} {α : Weight p} {β : Weight q} {γ : Weight u} {η : Weight v}
  (o : TailOrder α β γ η)

theorem exists_order (α : Weight p) (β : Weight q) :
    ∃ u v, ∃ (γ : Weight u) (η : Weight v), Nonempty (TailOrder α β γ η) := by
  rcases le_total (zeroLength β) (zeroLength α) with h | h
  · exact ⟨_, _, _, _, ⟨.left h⟩⟩
  · exact ⟨_, _, _, _, ⟨.right h⟩⟩

include o in
theorem bounds (ha : Antitone α) (hb : Antitone β) :
    Antitone γ ∧ Antitone η ∧ zeroLength η ≤ zeroLength γ := by
  cases o with
  | left h => exact ⟨ha, hb, h⟩
  | right h => exact ⟨hb, ha, h⟩

def second : Fin v → Fin p ⊕ Fin q := by
  cases o
  · exact Sum.inr
  · exact Sum.inl

theorem second_content (j : Fin v) :
    quaternionicContentCoordinates α β (o.second j) = content (sites γ η) (site η j) := by
  cases o <;> simp [second, quaternionicContentCoordinates, sites, add_comm]

def shifts (i : Fin u ⊕ Fin u) (j : Fin v ⊕ Fin v) :
    (Fin p ⊕ Fin p) × (Fin q ⊕ Fin q) := by
  cases o
  · exact (i, j)
  · exact (j, i)

def Admissible {n : ℕ} (a : Weight n) (i : Fin n ⊕ Fin n) : Prop :=
  Antitone (minusculeShift a i) ∧ ∀ j, 0 ≤ minusculeShift a i j

theorem admissible {i : Fin u ⊕ Fin u} {j : Fin v ⊕ Fin v}
    (hi : Admissible γ i) (hj : Admissible η j) :
    Admissible α (o.shifts i j).1 ∧ Admissible β (o.shifts i j).2 := by
  cases o
  · exact ⟨hi, hj⟩
  · exact ⟨hj, hi⟩

end TailOrder

end ClassicalFPP.SectionFive
