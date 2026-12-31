import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRealFrame

/-! Normalization of the indefinite quadratic form by a fixed diagonal matrix. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 440000

namespace ClassicalFPP.SectionSix.AxisOrder
open SectionSeven.Axes
variable {L R : Type} [DecidableEq L] [DecidableEq R]

def phase : L ⊕ R → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ Complex.I)

def normalized (X : Matrix (L ⊕ R) (L ⊕ R) ℂ) : Matrix (L ⊕ R) (L ⊕ R) ℂ :=
  Matrix.of fun i j ↦ phase i * X i j * (phase j)⁻¹

theorem normalized_skew (u v : L ⊕ R) (h : phase u = phase v) :
    normalized (Complex.I • skewUnit u v) = Complex.I • skewUnit u v := by
  have hu : phase u ≠ 0 := by cases u <;> simp [phase]
  ext i j
  by_cases h₁ : u = i ∧ v = j
  · rcases h₁ with ⟨rfl,rfl⟩
    simp only [normalized,of_apply,← h]
    field_simp
  by_cases h₂ : v = i ∧ u = j
  · rcases h₂ with ⟨rfl,rfl⟩
    simp only [normalized,of_apply,← h]
    field_simp
  simp [normalized,skewUnit,Matrix.single_apply,h₁,h₂]

theorem normalized_symmetric (u : L) (v : R) :
    normalized (symmetricUnit (.inl u) (.inr v)) =
      Complex.I • skewUnit (.inr v) (.inl u) := by
  ext (i|i) (j|j) <;>
    simp [normalized,phase,symmetricUnit,skewUnit,single_apply] <;>
    split_ifs <;> simp

theorem normalized_unpaired (u : L) (v : R) :
    normalized (-symmetricUnit (.inl u) (.inr v)) =
      Complex.I • skewUnit (.inl u) (.inr v) := by
  ext (i|i) (j|j) <;>
    simp [normalized,phase,symmetricUnit,skewUnit,single_apply] <;>
    split_ifs <;> simp

#print axioms normalized_skew
#print axioms normalized_symmetric
#print axioms normalized_unpaired
end ClassicalFPP.SectionSix.AxisOrder
