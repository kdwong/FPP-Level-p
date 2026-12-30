import ClassicalFPP.ComplexRankOne

/-! The strings through primitive vectors of weights zero and one. -/
noncomputable section
open LieAlgebra LieModule
set_option autoImplicit false

namespace ClassicalFPP.ComplexRankOne
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {h e f X : g}

theorem twice_zero (t : IsSl2Triple h e f) (hx : ⁅h,X⁆ = X) (he : ⁅e,X⁆ = 0) :
    ⁅f,⁅f,X⁆⁆ = 0 := by
  by_cases h₀ : X = 0
  · simp [h₀]
  have hp : t.HasPrimitiveVectorWith X (1:ℂ) :=
    ⟨h₀,hx.trans (one_smul ℂ X).symm,he⟩
  have hv := hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 1) (by simp)
  rw [show 1+1 = (2:ℕ) by rfl,pow_two,Module.End.mul_apply] at hv
  exact hv

theorem once_zero (t : IsSl2Triple h e f) (hx : ⁅h,X⁆ = 0) (he : ⁅e,X⁆ = 0) :
    ⁅f,X⁆ = 0 := by
  by_cases h₀ : X = 0
  · simp [h₀]
  have hp : t.HasPrimitiveVectorWith X (0:ℂ) :=
    ⟨h₀,hx.trans (zero_smul ℂ X).symm,he⟩
  have hv := hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
  rw [show 0+1 = (1:ℕ) by rfl,pow_one] at hv
  exact hv

end ClassicalFPP.ComplexRankOne
