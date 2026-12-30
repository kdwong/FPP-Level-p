import SharedGK.Modules.Basic
import ClassicalFPP.PairedMatrixRoots

/-! Conjugation by an invertible diagonal matrix in isotropic coordinates. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.IsotropicRescaling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {J : Type} [Fintype J] [DecidableEq J] (s : J → ℂˣ)
local notation "M" => Matrix J J ℂ

def ratio (i j : J) : ℂ := ↑(s i / s j)

theorem ratio_mul (i j k : J) : ratio s i j * ratio s j k = ratio s i k := by
  unfold ratio
  rw [← Units.val_mul,div_mul_div_cancel]

theorem ratio_inv (i j : J) : ratio s⁻¹ i j * ratio s i j = 1 := by
  unfold ratio
  rw [Pi.inv_apply,Pi.inv_apply,inv_div_inv,← Units.val_mul,div_mul_div_cancel,
    div_self',Units.val_one]

def rescale : M →ₗ[ℂ] M where
  toFun X := Matrix.of fun i j ↦ ratio s i j * X i j
  map_add' X Y := by ext i j; simp [mul_add]
  map_smul' c X := by ext i j; simp [mul_left_comm]

theorem rescale_apply (X : M) (i j : J) : rescale s X i j = ratio s i j * X i j := rfl

theorem rescale_mul (X Y : M) :
    rescale s (X * Y) = rescale s X * rescale s Y := by
  ext i k
  rw [rescale_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rescale_apply,rescale_apply,mul_mul_mul_comm (ratio s i j),ratio_mul]

theorem rescale_cancel (X : M) : rescale s⁻¹ (rescale s X) = X := by
  ext i j
  rw [rescale_apply,rescale_apply,← mul_assoc,ratio_inv,one_mul]

theorem rescale_diagonal (x : J → ℂ) : rescale s (Matrix.diagonal x) = Matrix.diagonal x := by
  ext i j
  by_cases hij : i = j <;> simp [rescale_apply,diagonal_apply,hij,ratio]

theorem rescale_single (i j : J) :
    rescale s (Matrix.single i j 1) = ratio s i j • Matrix.single i j 1 := by
  ext a b
  rw [rescale_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  simp

end ClassicalFPP.IsotropicRescaling
