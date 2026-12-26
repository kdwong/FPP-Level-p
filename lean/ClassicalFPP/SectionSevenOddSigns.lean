import ClassicalFPP.SectionSevenSignAction
import ClassicalFPP.SectionSevenSignRestriction

/-! The cases with an odd row and no nontrivial continuous residual group. -/

noncomputable section
open scoped Classical TensorProduct
open Module Representation ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ V]

/-- For split odd rank choose either full spin factor first. For
dimension difference one put the unique odd factor first. The even
factor, if present, need not be extended across the two chiralities. -/
theorem small_odd_axis_spin (C : Axes c X) {D : Axes c Y}
    (B : SignFactor D V) (hc : 0 < c) (hd : d ≤ 1)
    (ho : d ≠ 0 ∨ c % 2 = 1)
    (hdim : finrank ℂ X * finrank ℂ V = spinDimension (c+d) * spinDimension c) :
    AxisSpin d ((SignFactor.full C).representation B) := by
  refine ⟨hc,by omega,?_,?_,by omega,by omega⟩
  · rw [Module.finrank_tensorProduct, hdim, show spinDimension d = 1 by
      rw [spinDimension, Nat.sub_eq_zero_of_le hd]
      rfl, mul_one]
  intro _ i
  exact ⟨(C.axisEquiv i).rTensor V, fun s w ↦ C.axis_tensor i s (B.action s) w⟩

/-- In odd split rank the two lifts on full spinors already have
the required character on the tensor product. -/
theorem odd_split (C : Axes c X) (D : Axes c V) (ho : c % 2 = 1)
    (hx : finrank ℂ X = spinDimension c) (hy : finrank ℂ V = spinDimension c) :
    AxisSpin 0 ((SignFactor.full C).representation (SignFactor.full D)) :=
  small_odd_axis_spin C (SignFactor.full D) (by omega) (by decide) (.inr ho)
    (by rw [hx,hy,Nat.add_zero])

end ClassicalFPP.SectionSeven
