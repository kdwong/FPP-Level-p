import ClassicalFPP.SectionSixNilradical
import ClassicalFPP.IsotropicRescaling

/-! Normalization of a basis with pairwise orthogonal columns. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.IsotropicRescaling
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {J : Type} [Fintype J] [DecidableEq J] (s : J → ℂˣ)
local notation "M" => Matrix J J ℂ


def matrixLie : (M) ≃ₗ⁅ℂ⁆ (M) where
  toFun := rescale s
  invFun := rescale s⁻¹
  left_inv := rescale_cancel s
  right_inv X := by simpa only [inv_inv] using rescale_cancel s⁻¹ X
  map_add' := map_add (rescale s)
  map_smul' := map_smul (rescale s)
  map_lie' {X Y} := by
    change rescale s ⁅X,Y⁆ = ⁅rescale s X,rescale s Y⁆
    rw [Ring.lie_def,Ring.lie_def,map_sub,rescale_mul,rescale_mul]

theorem matrixLie_apply (X : M) (i j : J) :
    matrixLie s X i j = ratio s i j * X i j := rfl

theorem matrixLie_diagonal (x : J → ℂ) :
    matrixLie s (diagonal x) = diagonal x := rescale_diagonal s x

theorem matrixLie_theta (c : J → Bool) (X : M) :
    matrixLie s (matrixTheta c X) = matrixTheta c (matrixLie s X) := by
  ext i j
  change _ = rowSign (c i) * rowSign (c j) * (matrixLie s X i j)
  rw [matrixLie_apply,matrixLie_apply]
  change ratio s i j * (rowSign (c i) * rowSign (c j) * X i j) = _
  ring

local notation "D" => diagonal (fun i ↦ (s i : ℂ))
local notation "D'" => diagonal (fun i ↦ ((s i)⁻¹ : ℂˣ).val)

theorem rescale_as_product (X : M) :
    rescale s X = (D) * X * (D') := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,rescale_apply,ratio,div_eq_mul_inv,Units.val_mul]
  ring

theorem rescale_adjoint (A B : M) (hs : ∀ i, conj (s i : ℂ) = (s i : ℂ))
    (h : ∀ i j, conj (A j i) = (s i : ℂ)^2 * B i j) :
    (D) * B = (A * (D'))ᴴ := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.conjTranspose_apply,Matrix.mul_diagonal]
  change _ = conj (A j i * ((s i)⁻¹ : ℂˣ).val)
  rw [map_mul,h,Units.val_inv_eq_inv_val,map_inv₀,hs]
  have hi := (s i).ne_zero
  field_simp

theorem rescale_conjugation (A B X Y : M) (hs : ∀ i, conj (s i : ℂ) = (s i : ℂ))
    (h : ∀ i j, conj (A j i) = (s i : ℂ)^2 * B i j) (hy : Y = -Xᴴ) :
    rescale s (B * Y * A) = -(rescale s (B * X * A))ᴴ := by
  have he (Z : M) : rescale s (B * Z * A) = (A * (D'))ᴴ * Z * (A * (D')) := by
    rw [rescale_as_product,← rescale_adjoint s A B hs h]
    simp only [Matrix.mul_assoc]
  rw [he,he,hy]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]

end ClassicalFPP.IsotropicRescaling
