import AlgebraicFPP.CliffordSignFibre
import ClassicalFPP.SectionSevenEvenSigns

/-! The spinor in odd dimension and either prescribed half-spinor in even dimension. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open SpinClifford

namespace Axes
variable {I : Type} [Fintype I] [LinearOrder I]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (e : Fin c ↪ I)

def spinRow (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (ε : ℂ) : Submodule ℂ X :=
  if Even (Fintype.card I) then chirality F ε else ⊤

theorem preserves_spinRow (ε : ℂ) : (ofClifford F e).Preserves (spinRow F ε) := by
  intro s x hx
  by_cases he : Even (Fintype.card I)
  · rw [spinRow, if_pos he] at hx ⊢
    exact (halfLift F e he ε s ⟨x,hx⟩).property
  simp [spinRow, he]

end Axes
end ClassicalFPP.SectionSeven
