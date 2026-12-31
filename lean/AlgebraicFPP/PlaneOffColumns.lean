import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveFrame
import AlgebraicFPP.PlaneDiagonalLift
import AlgebraicFPP.PlaneWallProjection
import AlgebraicFPP.PlaneBlockProjector

/-! Agreement of the coarse and the fine grading on the selected pairs. -/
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
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}


namespace PairedLines
open SectionSeven.Axes SectionSeven.SignedOrder
variable {r n : ℕ} {R : PairedLines (Fin r × Bool) J}
  (S : Signed R Q 1) (b : Fin n ↪ Fin r)


theorem grade_off (x z : Fin r → ℝ) (j : Fin r) (e : x j = z j) :
    R.block j * (R.grade x - R.grade z) = 0 ∧ (R.grade x - R.grade z) * R.block j = 0 := by
  have h₁ (v : Fin r → ℝ) :
      R.block j * R.grade v = (v j:ℂ) • (R.block j * R.block j) := by
    rw [grade,Matrix.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Matrix.mul_smul]
    exact fun n _ hn ↦ by rw [Matrix.mul_smul,R.block_disjoint _ _ hn,smul_zero]
  have h₂ (v : Fin r → ℝ) :
      R.grade v * R.block j = (v j:ℂ) • (R.block j * R.block j) := by
    rw [grade,Matrix.sum_mul,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Matrix.smul_mul]
    exact fun n _ hn ↦ by rw [Matrix.smul_mul,R.block_disjoint _ _ hn.symm,smul_zero]
  constructor
  · rw [Matrix.mul_sub,h₁,h₁,e,sub_self]
  rw [Matrix.sub_mul,h₂,h₂,e,sub_self]

local notation "U" => (S.onList b).pair

theorem Signed.off_columns (x z : Fin r → ℝ) (e : ∀ i, x (b i) = z (b i)) :
    (U).frame.gl 1 * (R.grade x - R.grade z) = 0 ∧
    (R.grade x - R.grade z) * (U).frame.gl 1 = 0 := by
  let y : Fin r → ℝ := fun i ↦ if i ∈ Set.range b then 1 else 0
  have h (i) : i ∈ Set.range b ↔ 0 < y i := by
    unfold y
    split_ifs with hi <;> simp only [hi,lt_self_iff_false,zero_lt_one]
  rw [S.gl_indicator b h,grade,Matrix.sum_mul,Matrix.mul_sum]
  constructor
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.smul_mul]
    by_cases hi : i ∈ Set.range b
    · obtain ⟨j,rfl⟩ := hi
      rw [(grade_off x z _ (e j)).1,smul_zero]
    simp [indicator,show y i = 0 from if_neg hi]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.mul_smul]
  by_cases hi : i ∈ Set.range b
  · obtain ⟨j,rfl⟩ := hi
    rw [(grade_off x z _ (e j)).2,smul_zero]
  simp [indicator,show y i = 0 from if_neg hi]

end PairedLines
namespace PairedFrame
variable (P : PairedFrame Q ι)
theorem off_rows {D : Matrix J J ℂ} (h : D * P.frame.gl 1 = 0) :
    D * P.E = 0 ∧ D * P.T = 0 := by
  have a : P.frame.gl 1 * P.T = P.E := by
    rw [P.symmetric _ transpose_one,Matrix.mul_one,Matrix.mul_one,Matrix.add_mul,Matrix.mul_assoc,
      P.unitT,Matrix.mul_one,Matrix.mul_assoc,P.orth,Matrix.mul_zero,add_zero]
  have b : P.frame.gl 1 * P.E = P.T := by
    rw [P.symmetric _ transpose_one,Matrix.mul_one,Matrix.mul_one,Matrix.add_mul,Matrix.mul_assoc,
      P.orth',Matrix.mul_zero,Matrix.mul_assoc,P.unitE,Matrix.mul_one,zero_add]
  exact ⟨by rw [←a,←Matrix.mul_assoc,h,Matrix.zero_mul],
    by rw [←b,←Matrix.mul_assoc,h,Matrix.zero_mul]⟩

theorem along_off {D : Matrix J J ℂ} (h : P.frame.gl 1 * D = 0)
    (h' : D * P.frame.gl 1 = 0) (A : Matrix ι ι ℂ) :
    ⁅D,P.along A⁆ = 0 := by
  have ht : (P.frame.gl 1)ᵀ = P.frame.gl 1 := by
    rw [P.symmetric _ transpose_one,Matrix.mul_one,Matrix.mul_one,transpose_add,
      transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,add_comm]
  obtain ⟨hE,hT⟩ := P.off_rows h'
  have hd : Dᵀ * P.frame.gl 1 = 0 := by rw [←ht,←transpose_mul,h,transpose_zero]
  obtain ⟨he,ht'⟩ := P.off_rows hd
  have e₁ : P.Eᵀ * D = 0 := by simpa using congrArg Matrix.transpose he
  have e₂ : P.Tᵀ * D = 0 := by simpa using congrArg Matrix.transpose ht'
  rw [Ring.lie_def,along,Matrix.mul_add,Matrix.mul_one,Matrix.mul_add,←Matrix.mul_assoc,
    ←Matrix.mul_assoc,hE,Matrix.zero_mul,Matrix.zero_mul,zero_add,←Matrix.mul_assoc,
    ← Matrix.mul_assoc,hT,Matrix.zero_mul,Matrix.zero_mul,add_zero,Matrix.add_mul,
    Matrix.one_mul,Matrix.add_mul,Matrix.mul_assoc _ P.Eᵀ,Matrix.mul_assoc _ P.Tᵀ,e₁,e₂,
    Matrix.mul_zero,Matrix.mul_zero,add_zero,add_zero,sub_self]

#print axioms along_off
end PairedFrame
end ClassicalFPP.OrdinaryGrading
