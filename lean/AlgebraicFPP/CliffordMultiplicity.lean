import AlgebraicFPP.CliffordSignFibre
import ClassicalFPP.SectionSevenOddSigns

/-! The odd-dimensional row may occur in either position. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

namespace Axes.Preserves
variable {C : Axes c X} {D : Axes c Y}
    {U : Submodule ℂ X} {V : Submodule ℂ Y}
    (h : C.Preserves U) (k : D.Preserves V)

theorem swap [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (a : AxisSpin d (k.diagonalAction h)) : AxisSpin d (h.diagonalAction k) := by
  apply a.transfer (TensorProduct.comm ℂ U V)
  intro s w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => rw [diagonal_pure, TensorProduct.comm_tmul, TensorProduct.comm_tmul, diagonal_pure]


theorem odd_axis [FiniteDimensional ℂ X] [FiniteDimensional ℂ V]
    (h₀ : C.Preserves ⊤) (hc : 0 < c) (hd : d ≤ 1)
    (ho : d ≠ 0 ∨ c % 2 = 1)
    (hn : finrank ℂ X * finrank ℂ V = spinDimension (c+d) * spinDimension c) :
    AxisSpin d (h₀.diagonalAction k) := by
  let e : (⊤ : Submodule ℂ X) ≃ₗ[ℂ] X := Submodule.topEquiv
  apply (small_odd_axis_spin C k.factor hc hd ho hn).transfer (e.rTensor V)
  intro s w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    rw [diagonal_pure, LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul, SignFactor.pure]
    rfl

end Axes.Preserves
end ClassicalFPP.SectionSeven
