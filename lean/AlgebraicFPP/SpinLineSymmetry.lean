import AlgebraicFPP.SpinLineMultiplicity

/-! The multiplicity computation is independent of the placement of the paired axes. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]


open SpinClifford
namespace Axes

private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra

def firstAxes (c d : ℕ) : Fin c ↪ Fin (c + d) :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (@Fin.val (c+d)) h)⟩

theorem line_signs (hc : 0 < c) (hd : d ≤ 1)
    (F : CliffordAlgebra (form (Fin (c+d))) →ₐ[ℂ] End ℂ (standardSpace (Fin (c+d))))
    (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ (standardSpace (Fin c)))
    (ε δ : ℂ) (hε : ε * ε = 1) (hδ : δ * δ = 1) :
    AxisSpin (c := c) (W := spinRow F ε ⊗[ℂ] spinRow G δ) d
      ((preserves_spinRow F (firstAxes c d) ε).diagonalAction
      (preserves_spinRow G (Function.Embedding.refl _) δ)) := by
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · exact split_spin_signs hc F G ε δ hε hδ
  by_cases ho : (c+1) % 2 = 1
  · exact mixed_spin_signs hc ho (Or.inl ⟨rfl,rfl⟩) F G _ _ ε δ hε hδ
  apply Preserves.swap
  exact mixed_spin_signs hc (by omega) (Or.inr ⟨rfl,rfl⟩) G F _ _ δ ε hδ hε

end Axes
end ClassicalFPP.SectionSeven
