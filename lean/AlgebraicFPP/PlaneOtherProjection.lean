import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCircleSigns

/-! The projection on the sum of the isolated planes. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.SignedOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ}


namespace PairedLines
open SectionSeven.Axes

open OrdinaryInduction
variable {r : ℕ} {i k : Fin r} (R : PairedLines (Fin r × Bool) J)
    {y : Fin r → ℝ} {t : ℝ}


variable (U : Finset (Fin r))
def floorProj := ∑ n ∈ U, R.block n * R.block n

theorem floor_mul (h : i ∈ U) : R.floorProj U * R.block i = R.block i := by
  rw [floorProj,Matrix.sum_mul,Finset.sum_eq_single_of_mem _ h,R.cube]
  exact fun n _ hn ↦ by rw [Matrix.mul_assoc,R.block_disjoint _ _ hn.symm,Matrix.mul_zero]

theorem floor_circle (h : i ∈ U) : R.floorProj U * R.circle i = R.circle i := by
  rw [←R.circle_support i,←Matrix.mul_assoc,←Matrix.mul_assoc,R.floor_mul U h]

theorem floor_idem : R.floorProj U * R.floorProj U = R.floorProj U := by
  conv_lhs => rhs; rw [floorProj]
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [←Matrix.mul_assoc,R.floor_mul U hn]

theorem floor_disjoint (h : i ∉ U) : R.floorProj U * R.block i = 0 ∧
    R.block i * R.floorProj U = 0 := by
  rw [floorProj,Matrix.sum_mul,Matrix.mul_sum]
  constructor
  · exact Finset.sum_eq_zero fun n hn ↦ by
      rw [Matrix.mul_assoc,R.block_disjoint _ _ (ne_of_mem_of_not_mem hn h).symm,Matrix.mul_zero]
  exact Finset.sum_eq_zero fun n hn ↦ by
    rw [←Matrix.mul_assoc,R.block_disjoint _ _ (ne_of_mem_of_not_mem hn h),Matrix.zero_mul]

theorem floor_complement {z : Fin r → ℝ} (h : ∀ i ∈ U, z i = 0) :
    R.floorProj U * R.grade z = 0 ∧ R.grade z * R.floorProj U = 0 := by
  rw [grade,Matrix.mul_sum,Matrix.sum_mul]
  constructor
  · refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases hn : n ∈ U
    · simp [h n hn]
    rw [Matrix.mul_smul,(R.floor_disjoint U hn).1,smul_zero]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  by_cases hn : n ∈ U
  · simp [h n hn]
  rw [Matrix.smul_mul,(R.floor_disjoint U hn).2,smul_zero]

variable (h : ∀ i ∈ U, Isolated y i) {Z : Matrix J J ℂ} (hz : ⁅R.grade y,Z⁆ = 0)
include h hz

theorem floor_commutes : R.floorProj U * Z = Z * R.floorProj U := by
  rw [floorProj,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Matrix.mul_assoc,R.isolated_commutes (h n hn) Z hz,←Matrix.mul_assoc,
    R.isolated_commutes (h n hn) Z hz,Matrix.mul_assoc]

theorem floor_skew (S : Signed R Q 1) (hs : Z ∈ skewAdjointMatricesLieSubalgebra Q) :
    R.floorProj U * Z ∈ skewAdjointMatricesLieSubalgebra Q := by
  rw [floorProj,Matrix.sum_mul]
  refine (skewAdjointMatricesLieSubalgebra Q).toSubmodule.sum_mem fun n hn ↦ ?_
  have he : ⁅R.block n,Z⁆ = 0 := by
    rw [Ring.lie_def,sub_eq_zero,R.isolated_commutes (h n hn) Z hz]
  rw [←R.two_scalar S n] at he ⊢
  rw [←(Signed.two R S n).pair.frame.compression Z hs he]
  exact (Signed.two R S n).pair.frame.member _

theorem floor_fine (z : Fin r → ℝ) : ⁅R.grade z,R.floorProj U * Z⁆ = 0 := by
  rw [grade,Ring.lie_def,sub_eq_zero,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_smul,Matrix.smul_mul]
  by_cases hn : n ∈ U
  · rw [R.floor_commutes U h hz,←Matrix.mul_assoc,R.isolated_commutes (h n hn) _ hz,
      Matrix.mul_assoc,Matrix.mul_assoc,R.floor_mul U hn]
    rw [show R.block n * R.floorProj U = R.block n by
      rw [floorProj,Matrix.mul_sum,Finset.sum_eq_single_of_mem _ hn,←Matrix.mul_assoc,R.cube]
      exact fun i _ hi ↦ by rw [←Matrix.mul_assoc,R.block_disjoint _ _ hi,Matrix.zero_mul]]
  rw [←Matrix.mul_assoc,(R.floor_disjoint U hn).2,Matrix.zero_mul,
    R.floor_commutes U h hz,Matrix.mul_assoc,(R.floor_disjoint U hn).1,Matrix.mul_zero]

#print axioms floor_skew
#print axioms floor_fine
end PairedLines
end ClassicalFPP.OrdinaryGrading
