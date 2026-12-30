import ClassicalFPP.TraceCovariantPolynomial

/-! Highest homogeneous terms of the trace covariants. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g ι J : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix J J ℂ

namespace DualTraceFamilies
open Polynomial ShiftedAlternant
variable [Fintype ι] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} (D : DualTraceFamilies L ι)
  {σ : Type} [Fintype σ] (H : σ → g) (K : ι → g) (c : ι → ℂ)
local notation "Poly" => MvPolynomial σ ℂ

private theorem trace_step (Y : Mat) (T : g) (m : ℕ) :
    ∑ i, tracePair L T (D.b i) * (Y * L (D.d i) * (L T)^m).trace =
      (Y * (L T)^(m+1)).trace := by
  rw [pow_succ',← Matrix.mul_assoc]
  have he : ∑ i, tracePair L T (D.b i) • L (D.d i) = L T := by
    simpa only [map_sum,map_smul] using congrArg L (D.recover T)
  calc
    _ = (Y * (∑ i, tracePair L T (D.b i) • L (D.d i)) * (L T)^m).trace := by
      simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
    _ = _ := by rw [he]

/-- Along the line $t x$, the coefficient of $t^m$ is the trace against
the $m$-th power of the direction matrix. The inducing character and
the compact projection only affect lower degrees. -/
theorem coefficient_leading (x : σ → ℂ) (m : ℕ) (Y : Mat) :
    (along x (D.coefficient H K c m Y)).coeff m =
      (Y * (L (direction H x))^m).trace := by
  induction m generalizing Y with
  | zero =>
    rw [coefficient_zero,along_C,coeff_C_zero,pow_zero,mul_one]
  | succ m ih =>
    rw [D.coefficient_succ,map_sum,finsetSum_coeff,← D.trace_step]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let W := Y * L (D.d i)
    have hm (Z : Mat) : (along x (D.coefficient H K c m Z)).natDegree ≤ m :=
      (degree_along x _).trans (D.coefficient_degree H K c m Z)
    have hh := (degree_along x _).trans (D.scalar_degree H c i)
    have ht := coeff_mul_add_eq_of_natDegree_le hh (hm W)
    rw [add_comm 1 m] at ht
    rw [map_add,map_mul,coeff_add,coeff_eq_zero_of_natDegree_lt
      ((hm ⁅L (K i),W⁆).trans_lt (Nat.lt_succ_self m)),add_zero,ht,ih]
    rw [D.scalar_along]
    simp [coeff_C_mul_X,W]

end DualTraceFamilies
end ClassicalFPP
