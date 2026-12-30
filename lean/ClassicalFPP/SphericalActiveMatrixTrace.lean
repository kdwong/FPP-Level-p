import ClassicalFPP.MatrixSupportTrace
import Mathlib.Algebra.Lie.Killing

noncomputable section
open scoped Classical
open Matrix LieAlgebra
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {U : Type*} [Fintype U] [DecidableEq U]
local notation "EndU" => Matrix U U ℂ


private theorem trace_single (L : Module.End ℂ (EndU)) :
    LinearMap.trace ℂ (EndU) L = ∑ i, ∑ j, L (Matrix.single i j (1 : ℂ)) i j := by
  let f (i j : U) : Module.Dual ℂ (EndU) :=
    { toFun := fun X ↦ X i j
      map_add' := by intro A B; rfl
      map_smul' := by intro z B; rfl }
  have ex (X : EndU) : ∑ i, ∑ j, f i j X • Matrix.single i j (1 : ℂ) = X := by
    refine Eq.trans ?_ (Matrix.matrix_eq_sum_single X).symm
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    rfl
  have he : L = ∑ i, ∑ j, (f i j).smulRight (L (Matrix.single i j (1 : ℂ))) := by
    apply LinearMap.ext
    intro X
    exact (congrArg L (ex X)).symm.trans (by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smulRight_apply])
  conv_lhs => rw [he]
  simp only [map_sum,LinearMap.trace_smulRight]
  rfl

private theorem sandwich (X Y : EndU) (i j : U) :
    (X * (Matrix.single i j (1 : ℂ) * Y) : EndU) i j = X i i * Y j j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · simp
  · intro k _ h
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h,mul_zero]
  · simp

private theorem trace_ad_entry (X Y : EndU) (i j : U) :
    (ad ℂ (EndU) X * ad ℂ (EndU) Y) (Matrix.single i j 1) i j =
      ((X*Y) i i - X i i * Y j j) - (Y i i * X j j - (Y*X) j j) := by
  let E := Matrix.single i j (1 : ℂ)
  change (X*(Y*E-E*Y) - (Y*E-E*Y)*X) i j = _
  rw [Matrix.mul_sub, Matrix.sub_mul,← Matrix.mul_assoc X Y,
    Matrix.mul_assoc Y E,Matrix.mul_assoc E Y]
  simp only [E,Matrix.sub_apply,sandwich,Matrix.single_mul_apply_same,
    Matrix.mul_single_apply_same,mul_one,one_mul]

/-- The Killing form on the full matrix Lie algebra. -/
theorem matrix_killing (X Y : EndU) :
    killingForm ℂ (EndU) X Y =
      2 * (Fintype.card U : ℂ) * Matrix.trace (X*Y) - 2 * Matrix.trace X * Matrix.trace Y := by
  change LinearMap.trace ℂ (EndU) (ad ℂ (EndU) X * ad ℂ (EndU) Y) = _
  rw [trace_single]
  simp only [trace_ad_entry,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
  change (Fintype.card U : ℂ) * Matrix.trace (X*Y) - Matrix.trace X * Matrix.trace Y -
    (Matrix.trace Y * Matrix.trace X - (Fintype.card U : ℂ) * Matrix.trace (Y*X)) = _
  rw [Matrix.trace_mul_comm Y]
  ring

/-- An automorphism preserves the trace pairing with a traceless matrix
as soon as its image is also traceless. -/
theorem trace_pair_of_automorphism [Nonempty U] (e : (EndU) ≃ₗ⁅ℂ⁆ (EndU)) (X Y : EndU)
    (ht : Matrix.trace X = 0) (ht' : Matrix.trace (e X) = 0) :
    Matrix.trace (e Y * e X) = Matrix.trace (Y * X) := by
  have h := killingForm_of_equiv_apply e Y X
  rw [matrix_killing,matrix_killing,ht',ht,mul_zero,mul_zero,sub_zero,sub_zero] at h
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card U : ℂ) ≠ 0)) h
end ClassicalFPP.SectionNine.ActiveBlock
