import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitMatrices
import AlgebraicFPP.PlaneMatrixChambers
import AlgebraicFPP.PlaneFlags

/-! Restriction of the Killing character to the centres of the signed blocks. -/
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
variable (F : SplitMatrices P r J) (a : Grade r)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H a.val)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H a.val)
local notation "W" => SRV.elementCentralizer (F.H a.val)


theorem expand (z : Fin r → ℝ) : F.H z = ∑ i, (z i : ℂ) • F.axis i := by
  apply F.faithful
  rw [map_sum]
  suffices hh : ∀ p, F.L (F.H z) * F.R.e p =
      (∑ i, F.L ((z i : ℂ) • F.axis i)) * F.R.e p by
    simpa only [← Matrix.mul_sum,F.R.total,Matrix.mul_one] using
      (Finset.sum_congr (rfl : (Finset.univ : Finset (Spaces r)) = Finset.univ) (fun i _ ↦ hh i))
  intro p
  have he : (eigenvalue z p : ℂ) =
      ∑ i, (z i : ℂ) * (eigenvalue (Pi.single i 1) p : ℂ) := by
    rcases p with _|(i|i) <;> simp [eigenvalue,Pi.single_apply,apply_ite Complex.ofReal,mul_ite]
  rw [(F.axes z).left,he,Finset.sum_smul,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Matrix.smul_mul,axis,(F.axes _).left,mul_smul]

/-- A block of real dimension two contributes twice its determinant
parameter. In the line case the multiplicity factor is one. -/
def parameter (k : ℂ) (z : Fin r → ℝ) : Module.Dual ℂ (Fin r → ℂ) :=
  ∑ i, (k * (z i : ℂ)) • (LinearMap.proj i)

theorem parameter_motion (k : ℂ) (x : Fin r → ℝ) (I : Finset (Fin r)) (t : Ray) :
    parameter k x + (t.val : ℂ) • parameter k (slope I) =
      parameter k (SignedOrder.line x I t) := by
  unfold parameter
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul,← add_smul]
  have he : SignedOrder.line x I t i = x i + t.val * slope I i := by
    simpa only [SignedOrder.line,weight_pos] using weight_move I x t.val (.inl i)
  rw [he,Complex.ofReal_add,Complex.ofReal_mul,mul_add,mul_left_comm k (t.val:ℂ)]

variable (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)

include hn in
theorem parameter_apply (k : ℂ) (z : Fin r → ℝ) (X : G) :
    parameter k z ((F.dualAxes a hs ho).coordinates X) = (k * n⁻¹) * κ (F.H z) X := by
  rw [F.expand z,map_sum,LinearMap.sum_apply,Finset.mul_sum]
  unfold parameter
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change k * (z i : ℂ) * κ ((κ (F.axis i) (F.axis i))⁻¹ • F.axis i) X =
    k * n⁻¹ * κ ((z i : ℂ) • F.axis i) X
  rw [hn i,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

#print axioms expand
#print axioms parameter_apply
#print axioms parameter_motion
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
