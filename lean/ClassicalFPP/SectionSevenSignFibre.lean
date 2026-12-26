import ClassicalFPP.SectionSevenCharacter

/-! Restriction of compact multiplicities to the inducing fibre in
the minimal case. Injectivity of restriction suffices. -/

noncomputable section
open Module Representation
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {M W : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Signs c) W}

/-- The coefficient of a compact section takes values in the residual
spin multiplicity space and transforms under the inducing character. -/
structure SignFibre (ρ : Representation ℂ (Signs c) W)
    (M : Type*) [AddCommGroup M] [Module ℂ M] where
  χ : Signs c →* ℤˣ
  coefficient : M →ₗ[ℂ] W
  transforms : ∀ s m, ρ s (coefficient m) = ((χ s).val : ℂ) • coefficient m

namespace SignFibre

variable (B : SignFibre ρ M)

def restriction : M →ₗ[ℂ] IntertwiningMap (signLine B.χ) ρ where
  toFun m := ⟨LinearMap.toSpanSingleton ℂ W (B.coefficient m), fun s ↦
    LinearMap.ext fun z ↦ by
      change (((B.χ s).val : ℂ) * z) • B.coefficient m = ρ s (z • B.coefficient m)
      rw [map_smul, B.transforms, smul_smul, mul_comm]⟩
  map_add' m n := IntertwiningMap.ext (LinearMap.ext fun z ↦ by
    change z • B.coefficient (m + n) = z • B.coefficient m + z • B.coefficient n
    rw [map_add, smul_add])
  map_smul' z m := IntertwiningMap.ext (LinearMap.ext fun a ↦ by
    change a • B.coefficient (z • m) = z • (a • B.coefficient m)
    rw [map_smul, smul_comm])

theorem restriction_injective (h : Function.Injective B.coefficient) :
    Function.Injective B.restriction := by
  intro m m' he
  have eq := congrArg (fun T : IntertwiningMap (signLine B.χ) ρ ↦ T 1) he
  change (1 : ℂ) • B.coefficient m = (1 : ℂ) • B.coefficient m' at eq
  exact h (by simpa only [one_smul] using eq)

theorem multiplicity_one [Nontrivial M] [FiniteDimensional ℂ W] (A : AxisSpin d ρ)
    (h : Function.Injective B.coefficient) : finrank ℂ M = 1 := by
  have hi := B.restriction_injective h
  let _ : Nontrivial (IntertwiningMap (signLine B.χ) ρ) := hi.nontrivial
  let _ := FiniteDimensional.of_injective B.restriction hi
  have le := B.restriction.finrank_le_finrank_of_injective hi
  rw [A.multiplicity_one B.χ] at le
  exact le.antisymm (finrank_pos (R := ℂ) (M := M))

end SignFibre
end ClassicalFPP.SectionSeven
