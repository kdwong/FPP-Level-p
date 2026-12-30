import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CayleyCartanRoot

/-! Transport of roots across an equality of Cartan subalgebras. -/

noncomputable section
open LieAlgebra

namespace ClassicalFPP

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [IsKilling ℂ L]
  {a b : LieSubalgebra ℂ L} [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]

def rootEquivOfCartanEquality (h : a = b) : a.root ≃ b.root := by
  subst b
  exact Equiv.refl _

theorem rootSpace_rootEquivOfCartanEquality (h : a = b) (β : a.root) (x : L) :
    x ∈ rootSpace a (β.1 : a → ℂ) ↔
      x ∈ rootSpace b ((rootEquivOfCartanEquality h β).1 : b → ℂ) := by
  subst b
  rfl

end ClassicalFPP
