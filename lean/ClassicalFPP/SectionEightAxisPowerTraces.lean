import ClassicalFPP.SectionEightAxisSign
import ClassicalFPP.SectionEightSplitCentralizer
import ClassicalFPP.SectionEightDifferenceSupport
import ClassicalFPP.SymmetricPowerSums

/-! Even powers of a linear combination of the orthogonal split axes. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "A₀" i:arg => C.splitAxis hd i
local notation "M" i:arg => C.defining (A₀ i)
local notation "φ" => C.axisSection hd
open ABPTV DualTraceFamilies

private theorem power_sum_disjoint {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (a : ι → R) (h : ∀ i j, i ≠ j → a i * a j = 0) {m : ℕ} (hm : 0 < m) :
    (∑ i, a i) ^ m = ∑ i, a i ^ m := by
  change 1 ≤ m at hm
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [pow_succ,ih,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · exact (pow_succ _ _).symm
    · intro j _ hj
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [pow_succ,mul_assoc,h i j hj.symm,mul_zero]
    · simp

private theorem even_axis_power (i : Fin r) (m : ℕ) :
    (M i) ^ (2*(m+1)) = M i * M i := by
  rw [pow_mul,pow_two]
  induction m with
  | zero => rw [pow_one]
  | succ m ih =>
    rw [pow_succ,ih,← Matrix.mul_assoc,C.splitAxis_cube]

theorem axis_power_trace (m : ℕ) (x : Fin r → ℂ) :
    Matrix.trace (C.defining ((φ) x) ^ (2*(m+1))) =
      4 * PowerSums.power (2*(m+1)) x := by
  have h (i j : Fin r) (hij : i ≠ j) : (x i • M i) * (x j • M j) = 0 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,C.splitAxis_disjoint hd i j hij.symm,smul_zero,smul_zero]
  rw [axisSection_apply,map_sum]
  simp only [map_smul]
  rw [power_sum_disjoint _ h (by omega : 0 < 2*(m+1)),Matrix.trace_sum,
    PowerSums.power,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ht : Matrix.trace (M i * M i) = 4 := (C.trace_axes hd i i).trans (if_pos rfl)
  rw [smul_pow,C.even_axis_power,Matrix.trace_smul,ht,smul_eq_mul,mul_comm]

end ClassicalFPP.SectionEight.StarCoordinates
