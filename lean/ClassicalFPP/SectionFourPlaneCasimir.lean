import ClassicalFPP.SectionFourPlane
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The compact Casimir and its tensor-product decomposition in Lemma 4.9. -/

noncomputable section
open scoped TensorProduct Matrix

namespace ClassicalFPP.SectionFour.RealPlane

theorem rotation_transpose (a b : Fin 3) : (rotation a b).transpose = -rotation a b := by
  simp only [rotation, Matrix.transpose_sub, Matrix.transpose_single]
  abel

/-- The isotropy representation of `SO(3)` in the real-plane calculation. -/
def symmetricTracefree : Submodule ℂ Mat where
  carrier := {Y | Y.IsSymm ∧ Y.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    intro Y Z hY hZ
    exact ⟨hY.1.add hZ.1, by simp [Matrix.trace_add, hY.2, hZ.2]⟩
  smul_mem' := by
    intro c Y hY
    exact ⟨hY.1.smul c, by simp [Matrix.trace_smul, hY.2]⟩

theorem rotationAdjoint_preserves (a b : Fin 3) (Y : symmetricTracefree) :
    rotationAdjoint a b Y.val ∈ symmetricTracefree := by
  constructor
  · change (rotation a b * Y.val - Y.val * rotation a b).transpose =
      rotation a b * Y.val - Y.val * rotation a b
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Y.property.1, rotation_transpose]
    simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
    abel
  · change (rotation a b * Y.val - Y.val * rotation a b).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

def sourceRotation (a b : Fin 3) : Module.End ℂ symmetricTracefree where
  toFun Y := ⟨rotationAdjoint a b Y.val, rotationAdjoint_preserves a b Y⟩
  map_add' Y Z := Subtype.ext (map_add (rotationAdjoint a b) Y.val Z.val)
  map_smul' c Y := Subtype.ext (map_smul (rotationAdjoint a b) c Y.val)

@[simp] theorem sourceRotation_val (a b : Fin 3) (Y : symmetricTracefree) :
    (sourceRotation a b Y).val = rotationAdjoint a b Y.val := rfl

/-- The positive orthogonal Casimir for three infinitesimal rotations. -/
def orthogonalCasimir {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B C : Module.End ℂ V) : Module.End ℂ V := -(A * A + B * B + C * C)

theorem matrixCasimir_on_symmetricTracefree (Y : Mat) (hY : Y.IsSymm) (ht : Y.trace = 0) :
    orthogonalCasimir (rotationAdjoint 0 1) (rotationAdjoint 0 2) (rotationAdjoint 1 2) Y =
      (6 : ℂ) • Y := by
  have ht' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, add_assoc] using ht
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [orthogonalCasimir, rotationAdjoint, rotation, Matrix.mul_apply, Matrix.single,
      Matrix.of_apply, hY.apply 0 1, hY.apply 0 2, hY.apply 1 2]
  all_goals first | ring1 | linear_combination (norm := ring_nf) -2 * ht'

theorem sourceCasimir_eq_six :
    orthogonalCasimir (sourceRotation 0 1) (sourceRotation 0 2) (sourceRotation 1 2) =
      (6 : ℂ) • LinearMap.id := by
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  exact matrixCasimir_on_symmetricTracefree Y.val Y.property.1 Y.property.2

section Tensor

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def diagonalAction (A : Module.End ℂ V) (B : Module.End ℂ W) : Module.End ℂ (V ⊗[ℂ] W) :=
  TensorProduct.map A LinearMap.id + TensorProduct.map LinearMap.id B

def crossCasimir (A₀ A₁ A₂ : Module.End ℂ V) (B₀ B₁ B₂ : Module.End ℂ W) :
    Module.End ℂ (V ⊗[ℂ] W) :=
  TensorProduct.map A₀ B₀ + TensorProduct.map A₁ B₁ + TensorProduct.map A₂ B₂

/-- The diagonal compact Casimir is the sum of the two Casimirs minus
twice the tensor Casimir. -/
theorem diagonalCasimir_decomposition (A₀ A₁ A₂ : Module.End ℂ V)
    (B₀ B₁ B₂ : Module.End ℂ W) :
    orthogonalCasimir (diagonalAction A₀ B₀) (diagonalAction A₁ B₁) (diagonalAction A₂ B₂) =
      TensorProduct.map (orthogonalCasimir A₀ A₁ A₂) LinearMap.id +
        TensorProduct.map LinearMap.id (orthogonalCasimir B₀ B₁ B₂) -
          (2 : ℂ) • crossCasimir A₀ A₁ A₂ B₀ B₁ B₂ := by
  apply TensorProduct.ext'
  intro v w
  simp only [orthogonalCasimir, diagonalAction, crossCasimir, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  module

end Tensor

variable {W T : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]

/-- On `V₂ ⊗ V_k`, the Casimir eigenvalue of a `V_{k+1}` subspace forces
the tensor-Casimir eigenvalue `2-k`. The eigenvalue six on `V₂` is proved
on the actual traceless symmetric matrices. -/
theorem tensorCasimir_eigenvalue_of_compactCasimirs
    (B₀ B₁ B₂ : Module.End ℂ W) (k : ℂ)
    (hW : orthogonalCasimir B₀ B₁ B₂ = (k * (k + 1)) • LinearMap.id)
    (j : T →ₗ[ℂ] symmetricTracefree ⊗[ℂ] W)
    (hT : (orthogonalCasimir (diagonalAction (sourceRotation 0 1) B₀)
      (diagonalAction (sourceRotation 0 2) B₁)
      (diagonalAction (sourceRotation 1 2) B₂)).comp j = ((k + 1) * (k + 2)) • j) :
    (crossCasimir (sourceRotation 0 1) (sourceRotation 0 2) (sourceRotation 1 2) B₀ B₁ B₂).comp j =
      (2 - k) • j := by
  have h₀ : TensorProduct.map
      (orthogonalCasimir (sourceRotation 0 1) (sourceRotation 0 2) (sourceRotation 1 2))
      (LinearMap.id : Module.End ℂ W) = (6 : ℂ) • LinearMap.id := by
    rw [sourceCasimir_eq_six]
    apply TensorProduct.ext'
    intro v w
    simp [TensorProduct.smul_tmul']
  have h₁ : TensorProduct.map (LinearMap.id : Module.End ℂ symmetricTracefree)
      (orthogonalCasimir B₀ B₁ B₂) = (k * (k + 1)) • LinearMap.id := by
    rw [hW]
    apply TensorProduct.ext'
    intro v w
    simp [TensorProduct.tmul_smul]
  have hc := diagonalCasimir_decomposition (sourceRotation 0 1) (sourceRotation 0 2)
    (sourceRotation 1 2) B₀ B₁ B₂
  rw [h₀, h₁] at hc
  apply LinearMap.ext
  intro v
  have h := LinearMap.congr_fun hT v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [hc] at h
  change ((6 : ℂ) • j v + (k * (k + 1)) • j v -
    (2 : ℂ) • crossCasimir _ _ _ _ _ _ (j v)) = ((k + 1) * (k + 2)) • j v at h
  change crossCasimir _ _ _ _ _ _ (j v) = (2 - k) • j v
  apply smul_right_injective (symmetricTracefree ⊗[ℂ] W) (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    (2 : ℂ) • crossCasimir _ _ _ _ _ _ (j v) =
        ((6 : ℂ) • j v + (k * (k + 1)) • j v) -
          (((6 : ℂ) • j v + (k * (k + 1)) • j v) - (2 : ℂ) • crossCasimir _ _ _ _ _ _ (j v)) := by module
    _ = ((6 : ℂ) • j v + (k * (k + 1)) • j v) - (((k + 1) * (k + 2)) • j v) := by rw [← h]
    _ = (2 : ℂ) • ((2 - k) • j v) := by module

end ClassicalFPP.SectionFour.RealPlane
