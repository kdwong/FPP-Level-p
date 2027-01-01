import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKillingParameter
import AlgebraicFPP.IntegralFlagParameter

/-! The determinant character is the same multiple of the Killing form on every real block. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable {R : IntegralDatum} (F : SplitMatrices P R.blockNumber J) (a : Grade R.blockNumber)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n * R.blockDimension i)

include hn in
theorem determinantParameter_apply (z : Fin R.blockNumber → ℝ) (X : G) :
    R.determinantParameter z ((F.dualAxes a hs ho).coordinates X) = n⁻¹ * κ (F.H z) X := by
  rw [F.expand z,map_sum,LinearMap.sum_apply,Finset.mul_sum]
  unfold IntegralDatum.determinantParameter
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change R.blockDimension i * (z i : ℂ) * κ ((κ (F.axis i) (F.axis i))⁻¹ • F.axis i) X =
    n⁻¹ * κ ((z i : ℂ) • F.axis i) X
  rw [hn i,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  rw [mul_inv]
  have hi := R.blockDimension_ne_zero i
  field_simp
  <;> ring

#print axioms determinantParameter_apply
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
