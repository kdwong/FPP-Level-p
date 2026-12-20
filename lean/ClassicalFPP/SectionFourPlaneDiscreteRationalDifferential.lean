import ClassicalFPP.SectionFourPlaneDiscreteRationalCovariance
import ClassicalFPP.RationalTangent

/-! Differentiation of the full rational compact action on the existing
plane discrete-series space. -/

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "V" => planeDiscreteCarrier

private theorem tangent_one (D : AlgebraicGroupLieAlgebra ℂ O) :
    tangentFunctional O D 1 = 0 := by
  change Coalgebra.counit (D.val 1) = 0
  simp

/-- The compact tangent in isotropic coordinates is diagonal of trace
zero; the off-diagonal tangents vanish on the entire orthogonal group. -/
theorem planeOrthogonal_tangent_entries (D : AlgebraicGroupLieAlgebra ℂ O) :
    tangentFunctional O D ((M) 0 1) = 0 ∧
    tangentFunctional O D ((M) 1 0) = 0 ∧
    tangentFunctional O D ((M) 1 1) = -tangentFunctional O D ((M) 0 0) := by
  have hb := congrArg (tangentFunctional O D)
    (planeOrthogonalGenericMatrix_row_product 0)
  have hc := congrArg (tangentFunctional O D)
    (planeOrthogonalGenericMatrix_row_product 1)
  have h := congrArg (tangentFunctional O D)
    planeOrthogonalGenericMatrix_opposite_sum
  have hε₀₀ : Coalgebra.counit (R := ℂ) ((M) 0 0) = 1 := by
    simpa using planeOrthogonalGenericMatrix_counit 0 0
  have hε₀₁ : Coalgebra.counit (R := ℂ) ((M) 0 1) = 0 := by
    simpa using planeOrthogonalGenericMatrix_counit 0 1
  have hε₁₀ : Coalgebra.counit (R := ℂ) ((M) 1 0) = 0 := by
    simpa using planeOrthogonalGenericMatrix_counit 1 0
  have hε₁₁ : Coalgebra.counit (R := ℂ) ((M) 1 1) = 1 := by
    simpa using planeOrthogonalGenericMatrix_counit 1 1
  rw [tangentFunctional_mul, hε₀₀, hε₀₁] at hb
  rw [tangentFunctional_mul, hε₁₀, hε₁₁] at hc
  simp only [mul_zero, mul_one, one_mul, add_zero, zero_mul, map_zero, zero_add] at hb hc
  refine ⟨hb, hc, ?_⟩
  rw [map_add, tangentFunctional_mul, tangentFunctional_mul,
    hε₀₀, hε₀₁, hε₁₀, hε₁₁, tangent_one D] at h
  simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem tangent_power_one (D : AlgebraicGroupLieAlgebra ℂ O)
    (x : O) (hx : Coalgebra.counit (R := ℂ) x = 1) (r : ℕ) :
    tangentFunctional O D (x ^ r) = (r : ℂ) * tangentFunctional O D x := by
  induction r with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using tangent_one D
  | succ r ih =>
    have he : Coalgebra.counit (R := ℂ) (x ^ r) = 1 := by
      change Bialgebra.counitAlgHom ℂ O (x ^ r) = 1
      rw [map_pow]
      change Coalgebra.counit (R := ℂ) x ^ r = 1
      rw [hx, one_pow]
    rw [pow_succ, tangentFunctional_mul, ih, hx, he, mul_one, one_mul]
    push_cast
    ring

private theorem tangent_power_zero (D : AlgebraicGroupLieAlgebra ℂ O)
    (x : O) (hx : tangentFunctional O D x = 0) (r : ℕ) :
    tangentFunctional O D (x ^ r) = 0 := by
  induction r with
  | zero => simpa only [pow_zero] using tangent_one D
  | succ r ih =>
    simp only [pow_succ, tangentFunctional_mul, ih, hx,
      zero_mul, mul_zero, add_zero]

/-- The derivative of the rational orthogonal action is exactly the
existing compact Cartan operator with the defining tangent coefficient. -/
theorem planeDiscreteRationalCompact_differential (k : ℕ) (hk : 0 < k)
    (D : AlgebraicGroupLieAlgebra ℂ O) :
    letI := planeDiscreteRationalCompact k hk
    (coactComponent (tangentFunctional O D) : Module.End ℂ V) =
      tangentFunctional O D ((M) 0 0) • planeDiscreteH k := by
  letI := planeDiscreteRationalCompact k hk
  obtain ⟨hb, hc, hd⟩ := planeOrthogonal_tangent_entries D
  have ha (r : ℕ) := tangent_power_one D ((M) 0 0)
    (by simpa using planeOrthogonalGenericMatrix_counit 0 0) r
  have he (r : ℕ) := tangent_power_one D ((M) 1 1)
    (by simpa using planeOrthogonalGenericMatrix_counit 1 1) r
  have hb' (r : ℕ) := tangent_power_zero D ((M) 0 1) hb r
  have hc' (r : ℕ) := tangent_power_zero D ((M) 1 0) hc r
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ z
  rw [← Finsupp.smul_single_one (s, n) z, map_smul, map_smul]
  congr 1
  change LinearMap.tensorComponent (tangentFunctional O D)
      (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n)) =
    tangentFunctional O D ((M) 0 0) •
      (planeDiscreteH k (planeDiscreteBasis s n))
  rw [planeDiscreteRationalCompactCoact_basis k s n]
  simp only [map_sum, map_add, LinearMap.tensorComponent_tmul,
    planeOrthogonalPowerCoefficient, Fintype.sum_bool]
  cases s <;>
    simp only [Bool.false_eq_true, if_false, if_true, ha, he, hb', hc', hd,
      zero_smul, zero_add, add_zero, planeDiscreteH_basis k,
      planeDiscreteWeight, smul_smul]
  all_goals congr 1 <;> push_cast <;> ring

end ClassicalFPP.SectionFour.RealPlane
