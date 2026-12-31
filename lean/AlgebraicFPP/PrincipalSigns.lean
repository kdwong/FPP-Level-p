import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRealFrame

/-! An orthogonal matrix preserving each row and each split axis
has equal signs on the two basis vectors paired by that axis. -/

noncomputable section
open Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 310000

namespace ClassicalFPP.SectionSeven.Axes
namespace PairedColumn

variable {J : Type} [Fintype J] [DecidableEq J] {S : Matrix J J ℂ}
  {a b : J} {z w : ℂ}

def Signed (S : Matrix J J ℂ) (a : J) (z : ℂ) : Prop :=
  ∀ k, S k a = if k = a then z else 0

private theorem single_right (S : Matrix J J ℂ) (a b i j : J) :
    (S * single a b (1:ℂ)) i j = if j = b then S i a else 0 := by
  split
  · subst j; rw [mul_single_apply_same,mul_one]
  next h => exact mul_single_apply_of_ne _ _ _ _ _ h _

private theorem single_left (S : Matrix J J ℂ) (a b i j : J) :
    (single a b (1:ℂ) * S) i j = if i = a then S b j else 0 := by
  split
  · subst i; rw [single_mul_apply_same,one_mul]
  next h => exact single_mul_apply_of_ne _ _ _ _ _ h _

private theorem col (h : symmetricUnit a b * S = S * symmetricUnit a b)
    (hab : a ≠ b) (hz : S a b = 0) : Signed S a (S b b) := by
  intro i
  have hi := congrArg (fun U : Matrix J J ℂ ↦ U i b) h
  simpa only [symmetricUnit,Matrix.add_mul,Matrix.mul_add,Matrix.add_apply,single_left,single_right,
    hz,ite_self,add_zero,if_neg hab.symm,if_true,eq_self] using hi.symm

theorem pair (h : symmetricUnit a b * S = S * symmetricUnit a b)
    (hab : a ≠ b) (hz : S a b = 0) (hw : S b a = 0) :
    Signed S a (S b b) ∧ Signed S b (S b b) := by
  have hu := col h hab hz
  have he : S a a = S b b := by simpa using hu a
  have hv : symmetricUnit b a = symmetricUnit a b := add_comm _ _
  exact ⟨hu,he ▸ col (by rw [hv,h]) hab.symm hw⟩

theorem square (ha : Signed S a z) (ho : Sᵀ * S = 1) : z*z = 1 := by
  have ht := congrArg (fun U : Matrix J J ℂ ↦ U a a) ho
  unfold Signed at ha
  simpa [Matrix.mul_apply,ha,ite_mul] using ht

theorem column (ha : Signed S a z) (b : J) :
    S * single a b (1:ℂ) = z • single a b (1:ℂ) := by
  ext i j
  unfold Signed at ha
  rw [single_right,ha,Matrix.smul_apply,smul_eq_mul,single_apply]
  by_cases h : j = b <;> by_cases g : i = a <;> simp [*] <;> grind

theorem row (ha : Signed S a z) (ho : Sᵀ * S = 1) (b : J) :
    single b a 1 * S = z • single b a 1 := by
  have ht := congrArg Matrix.transpose (column ha b)
  rw [transpose_mul,transpose_single,transpose_smul,transpose_single] at ht
  calc
    _ = (z*z) • (single b a 1 * S) := by rw [square ha ho,one_smul]
    _ = z • ((z • single b a 1) * S) := by rw [Matrix.smul_mul,smul_smul]
    _ = _ := by rw [←ht,Matrix.mul_assoc,ho,Matrix.mul_one,ht]

theorem skew (ha : Signed S a z) (hb : Signed S b w) (ho : Sᵀ * S = 1) :
    S * skewUnit a b = ((z*w) • skewUnit a b) * S := by
  rw [skewUnit,Matrix.mul_sub,column ha,column hb,Matrix.smul_mul,Matrix.sub_mul,
    row hb ho,row ha ho,smul_sub,smul_smul,smul_smul,mul_assoc,square hb ho,
    mul_one,mul_comm z w,mul_assoc,square ha ho,mul_one]

#print axioms pair
#print axioms skew
end PairedColumn
end ClassicalFPP.SectionSeven.Axes
