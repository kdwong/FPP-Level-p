import ClassicalFPP.SectionSixRectangleTrace

/-! The trace of the diagonal adjoint action on the noncompact unitary nilradical. -/

noncomputable section
open Matrix Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The off-diagonal matrices whose nonzero entries have strictly positive grading. -/
def unitaryPositiveNoncompactMatrices (a : L → ℝ) (b : R → ℝ) :
    Submodule ℂ (Matrix (L ⊕ R) (L ⊕ R) ℂ) where
  carrier := {M | (∀ i j, M (.inl i) (.inl j) = 0) ∧
    (∀ i j, M (.inr i) (.inr j) = 0) ∧
    (∀ i j, ¬ b j < a i → M (.inl i) (.inr j) = 0) ∧
    (∀ j i, ¬ a i < b j → M (.inr j) (.inl i) = 0)}
  zero_mem' := by simp
  add_mem' hM hN := by
    rcases hM with ⟨hM₁, hM₂, hM₃, hM₄⟩
    rcases hN with ⟨hN₁, hN₂, hN₃, hN₄⟩
    exact ⟨by simpa using fun i j ↦ congrArg₂ (· + ·) (hM₁ i j) (hN₁ i j),
      by simpa using fun i j ↦ congrArg₂ (· + ·) (hM₂ i j) (hN₂ i j),
      by simpa using fun i j h ↦ congrArg₂ (· + ·) (hM₃ i j h) (hN₃ i j h),
      by simpa using fun j i h ↦ congrArg₂ (· + ·) (hM₄ j i h) (hN₄ j i h)⟩
  smul_mem' z M hM := by
    rcases hM with ⟨hM₁, hM₂, hM₃, hM₄⟩
    exact ⟨by simpa using fun i j ↦ congrArg (z • ·) (hM₁ i j),
      by simpa using fun i j ↦ congrArg (z • ·) (hM₂ i j),
      by simpa using fun i j h ↦ congrArg (z • ·) (hM₃ i j h),
      by simpa using fun j i h ↦ congrArg (z • ·) (hM₄ j i h)⟩

def unitaryPositiveRectangleEquiv (a : L → ℝ) (b : R → ℝ) :
    unitaryPositiveNoncompactMatrices a b ≃ₗ[ℂ]
      (NoncompactPositiveRectangle a b ⊕ NoncompactPositiveRectangle b a → ℂ) where
  toFun M := Sum.elim (fun p ↦ M.val (.inl p.val.1) (.inr p.val.2))
    (fun p ↦ M.val (.inr p.val.1) (.inl p.val.2))
  invFun f := ⟨Matrix.fromBlocks 0
    (positiveRectangleFill a b (fun p ↦ f (.inl p)))
    (positiveRectangleFill b a (fun p ↦ f (.inr p))) 0, by
      refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_⟩
      · intro i j h
        simp [positiveRectangleFill, h]
      · intro j i h
        simp [positiveRectangleFill, h]⟩
  left_inv M := by
    apply Subtype.ext
    ext (i | j) (i' | j')
    · exact (M.property.1 i i').symm
    · by_cases h : b j' < a i
      · simp [positiveRectangleFill, h]
      · simp [positiveRectangleFill, h, M.property.2.2.1 i j' h]
    · by_cases h : a i' < b j
      · simp [positiveRectangleFill, h]
      · simp [positiveRectangleFill, h, M.property.2.2.2 j i' h]
    · exact (M.property.2.1 j j').symm
  right_inv f := by
    funext p
    rcases p with p | p <;> simp [positiveRectangleFill, p.property]
  map_add' M N := by funext p; cases p <;> rfl
  map_smul' z M := by funext p; cases p <;> rfl

def unitaryNilradicalCartanAction (a : L → ℝ) (b : R → ℝ) (d : L → ℂ) (e : R → ℂ) :
    Module.End ℂ (unitaryPositiveNoncompactMatrices a b) where
  toFun M := ⟨fun i j ↦ (Sum.elim d e i - Sum.elim d e j) * M.val i j, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      change (d i - d j) * M.val (.inl i) (.inl j) = 0
      rw [M.property.1 i j, mul_zero]
    · intro i j
      change (e i - e j) * M.val (.inr i) (.inr j) = 0
      rw [M.property.2.1 i j, mul_zero]
    · intro i j h
      change (d i - e j) * M.val (.inl i) (.inr j) = 0
      rw [M.property.2.2.1 i j h, mul_zero]
    · intro j i h
      change (e j - d i) * M.val (.inr j) (.inl i) = 0
      rw [M.property.2.2.2 j i h, mul_zero]⟩
  map_add' M N := by
    apply Subtype.ext
    ext i j
    exact mul_add _ _ _
  map_smul' z M := by
    apply Subtype.ext
    ext i j
    change (Sum.elim d e i - Sum.elim d e j) * (z * M.val i j) =
      z * ((Sum.elim d e i - Sum.elim d e j) * M.val i j)
    ring

theorem unitaryNilradicalCartanAction_eq_bracket (a : L → ℝ) (b : R → ℝ)
    (d : L → ℂ) (e : R → ℂ) (M : unitaryPositiveNoncompactMatrices a b) :
    (unitaryNilradicalCartanAction a b d e M).val =
      Matrix.diagonal (Sum.elim d e) * M.val - M.val * Matrix.diagonal (Sum.elim d e) := by
  ext i j
  change (Sum.elim d e i - Sum.elim d e j) * M.val i j = _
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

def unitaryRectangleDiagonalAction (a : L → ℝ) (b : R → ℝ) (d : L → ℂ) (e : R → ℂ) :
    Module.End ℂ (NoncompactPositiveRectangle a b ⊕ NoncompactPositiveRectangle b a → ℂ) where
  toFun f p := Sum.elim (fun ij ↦ d ij.val.1 - e ij.val.2)
    (fun ji ↦ e ji.val.1 - d ji.val.2) p * f p
  map_add' f g := by funext p; exact mul_add _ _ _
  map_smul' z f := by
    funext p
    change _ * (z * f p) = z * (_ * f p)
    ring

theorem unitaryNilradicalCartanAction_trace (a : L → ℝ) (b : R → ℝ)
    (d : L → ℂ) (e : R → ℂ) :
    LinearMap.trace ℂ (unitaryPositiveNoncompactMatrices a b)
      (unitaryNilradicalCartanAction a b d e) =
      (∑ p : NoncompactPositiveRectangle a b, (d p.val.1 - e p.val.2)) +
        ∑ p : NoncompactPositiveRectangle b a, (e p.val.1 - d p.val.2) := by
  let E := unitaryPositiveRectangleEquiv a b
  let A := unitaryNilradicalCartanAction a b d e
  have hc : E.conj A = unitaryRectangleDiagonalAction a b d e := by
    apply LinearMap.ext
    intro f
    have hi (M : unitaryPositiveNoncompactMatrices a b) :
        E (A M) = unitaryRectangleDiagonalAction a b d e (E M) := by
      funext p
      cases p <;> rfl
    change E (A (E.symm f)) = _
    simpa only [LinearEquiv.apply_symm_apply] using hi (E.symm f)
  rw [← LinearMap.trace_conj' A E, hc]
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ
    (NoncompactPositiveRectangle a b ⊕ NoncompactPositiveRectangle b a))]
  change (∑ p, LinearMap.toMatrix _ _ (unitaryRectangleDiagonalAction a b d e) p p) = _
  simp [LinearMap.toMatrix_apply, unitaryRectangleDiagonalAction, Fintype.sum_sum_type]

end ClassicalFPP.SectionSix
