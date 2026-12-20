import ClassicalFPP.SplitSymplecticEndTensorAction

/-! The matrix and tensor-Casimir identities in Lemma 4.9. -/

noncomputable section

open scoped TensorProduct Matrix

namespace ClassicalFPP.SectionFour.RealPlane

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- The standard infinitesimal rotation in the indicated coordinate plane. -/
def rotation (a b : Fin 3) : Mat := Matrix.single a b 1 - Matrix.single b a 1

/-- The adjoint action of an infinitesimal rotation on matrices. -/
def rotationAdjoint (a b : Fin 3) : Module.End ℂ Mat :=
  LinearMap.mulLeft ℂ (rotation a b) - LinearMap.mulRight ℂ (rotation a b)

/-- The compact component for the parabolic with nilradical spanned by
`E₂₀` and `E₂₁`. -/
def compactPart (Y : Mat) : Mat :=
  -(Y 0 2) • rotation 0 2 - (Y 1 2) • rotation 1 2

variable {W E : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]

/-- The three terms of the orthogonal tensor Casimir. -/
def tensorCasimir (σ : Mat →ₗ[ℂ] Module.End ℂ W) : Module.End ℂ (Mat ⊗[ℂ] W) :=
  TensorProduct.map (rotationAdjoint 0 1) (σ (rotation 0 1)) +
    TensorProduct.map (rotationAdjoint 0 2) (σ (rotation 0 2)) +
      TensorProduct.map (rotationAdjoint 1 2) (σ (rotation 1 2))

/-- Evaluation of the moving term at the active coordinate. -/
def activeEvaluation (φ : W →ₗ[ℂ] E) : Mat ⊗[ℂ] W →ₗ[ℂ] E :=
  TensorProduct.lift
    { toFun := fun Y ↦ (Y 2 2) • φ
      map_add' := fun Y Z ↦ by simp [add_smul]
      map_smul' := fun c Y ↦ by simp [smul_smul] }

theorem activeEvaluation_tmul (φ : W →ₗ[ℂ] E) (Y : Mat) (w : W) :
    activeEvaluation φ (Y ⊗ₜ[ℂ] w) = (Y 2 2) • φ w := rfl

theorem rotationAdjoint_active (Y : Mat) :
    rotationAdjoint 0 1 Y 2 2 = 0 ∧
      rotationAdjoint 0 2 Y 2 2 = -(Y 0 2 + Y 2 0) ∧
      rotationAdjoint 1 2 Y 2 2 = -(Y 1 2 + Y 2 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [rotationAdjoint, rotation, Matrix.mul_apply, Matrix.single, Matrix.of_apply] <;> ring

/-- The identity `Φ₀ Ωₒ = 2 φ(W_Y ·)` in Lemma 4.9. It holds for every
linear action on the coefficient space. -/
theorem tensorCasimir_activeEvaluation (σ : Mat →ₗ[ℂ] Module.End ℂ W)
    (φ : W →ₗ[ℂ] E) (Y : Mat) (hY : Y.IsSymm) (w : W) :
    activeEvaluation φ (tensorCasimir σ (Y ⊗ₜ[ℂ] w)) =
      (2 : ℂ) • φ (σ (compactPart Y) w) := by
  obtain ⟨h₀, h₁, h₂⟩ := rotationAdjoint_active Y
  simp only [tensorCasimir, LinearMap.add_apply, TensorProduct.map_tmul,
    map_add, activeEvaluation_tmul, h₀, h₁, h₂, zero_smul, zero_add]
  rw [hY.apply 0 2, hY.apply 1 2]
  simp only [compactPart, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_sub, smul_smul]
  module

/-- Substitution of the target tensor-Casimir eigenvalue `2-k` gives the
real-plane transition constant `(k+1)/2`. The normalization contributes
the half-trace `3/2`. -/
theorem transition_constant_of_tensorCasimir
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    (σ : Mat →ₗ[ℂ] Module.End ℂ W) (φ : W →ₗ[ℂ] E)
    (j : T →ₗ[ℂ] Mat ⊗[ℂ] W) (k u : ℂ)
    (hj : (tensorCasimir σ).comp j = (2 - k) • j) :
    (((u + 3 / 2) • activeEvaluation φ) -
        (1 / 2 : ℂ) • (activeEvaluation φ).comp (tensorCasimir σ)).comp j =
      (u + (k + 1) / 2) • (activeEvaluation φ).comp j := by
  ext v
  have h := LinearMap.congr_fun hj v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, h,
    map_smul]
  module

end ClassicalFPP.SectionFour.RealPlane
