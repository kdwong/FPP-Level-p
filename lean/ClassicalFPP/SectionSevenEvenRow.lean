import ClassicalFPP.SectionSevenWeightSpan
import ClassicalFPP.SectionSevenFibres

/-! The even compact factor in all ranks. In rank one it is a character.
In higher rank the weight diagram is obtained from the Lie module. -/

noncomputable section
open scoped Classical
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The type D convention in rank one. -/
def EvenRow.circle {u : V} (l : Fin 1 → ℕ) (hu : u ≠ 0) (hline : ℂ ∙ u = ⊤) :
    EvenRow l u where
  space w := if w = highestRow l ∅ then ⊤ else ⊥
  spans := top_unique (le_iSup_of_le (highestRow l ∅) (by simp))
  diagram := by
    constructor
    · intro _ _ i j h
      omega
    intro w hw t _
    by_cases he : w = highestRow l ∅
    · rw [he]
    exact (hw (if_neg he)).elim
  highest := by rw [if_pos rfl, hline]
  nonzero := hu

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    {h : LieSubalgebra ℂ g} [h.IsCartanSubalgebra] {H : h}
    {e : Basis (Fin r) ℂ (Dual ℂ h)} [LieRingModule g V] [LieModule ℂ g V]
    [Module.Finite ℂ V] [LieModule.IsIrreducible ℂ g V]

def StandardD.row (D : StandardD h e H) (b : (IsKilling.rootSystem h).Base)
    {l : Fin r → ℕ} {u : V}
    (hu : IsHighestWeightVector h (positiveRootSubalgebra h H)
      (halfRow e (highestRow l ∅)) u) : EvenRow l u where
  space w := (LieModule.weightSpace V (fun Y : h ↦ halfRow e w Y)).toSubmodule
  spans := D.weight_span hu
  diagram := by
    have eq : (fun w ↦ (LieModule.weightSpace V
        (fun Y : h ↦ halfRow e w Y)).toSubmodule ≠ ⊥) = WeightOccurs h e V := by
      funext w
      simp [WeightOccurs]
    rw [eq]
    exact D.diagram hu b
  highest := highestWeight_weightSpace_eq_span h H D.regular_root _ u hu
  nonzero := hu.1

end ClassicalFPP.SectionSeven
