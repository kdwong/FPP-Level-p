import AlgebraicFPP.SphericalShift
import SharedGK.Modules.Basic

noncomputable section
namespace ClassicalFPP.SectionNine
set_option autoImplicit false
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

/-- The real inducing parameter in arbitrary order, extended complex linearly. -/
def orderedWeight (ν : I → ℝ) (σ : S) : Module.Dual ℂ (I → ℂ) where
  toFun a := ∑ i, (ν (σ i) : ℂ) * a i
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' z x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem exponent_sum (d : ℝ) (ν : I → ℝ) (σ : S) (x : I → ℂ) :
    (1 / 2 : ℂ) * (∑ i : I, ((d * (n - 2 * (i.val : ℝ)) : ℝ) : ℂ) * x i) +
        orderedWeight ν σ x = normalizedExponent d ν σ x := by
  change _ + (∑ i, (ν (σ i) : ℂ) * x i) = _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

end ClassicalFPP.SectionNine
