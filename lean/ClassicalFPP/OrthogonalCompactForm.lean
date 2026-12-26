import ClassicalFPP.OrthogonalIsotropicGraph

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Matrix

namespace ClassicalFPP.OrthogonalIsotropicGraph

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)
local notation "E[" I "," K "]" => (I ⊕ (I ⊕ K) → ℝ)

theorem specialOrthogonal_square_sum (A : SO[T]) (u : T → ℝ) :
    (A.val *ᵥ u) ⬝ᵥ (A.val *ᵥ u) = u ⬝ᵥ u := by
  have hA := (Matrix.mem_orthogonalGroup_iff' T ℝ).mp A.property.1
  calc
    (A.val *ᵥ u) ⬝ᵥ (A.val *ᵥ u) = u ⬝ᵥ A.valᵀ *ᵥ (A.val *ᵥ u) :=
      (Matrix.dotProduct_transpose_mulVec A.val u (A.val *ᵥ u)).symm
    _ = u ⬝ᵥ u := by rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

theorem signatureForm_eq (x : E[T,J]) :
    signatureForm x = (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) -
      (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := by
  simp [signatureForm, QuadraticMap.weightedSumSquares_apply,
    Fintype.sum_sum_type, dotProduct, sub_eq_add_neg, Finset.sum_neg_distrib]

theorem compactAction_preserves_signatureForm (g : SO[T] × SO[T ⊕ J]) (x : E[T,J]) :
    signatureForm (compactAction g x) = signatureForm x := by
  rw [signatureForm_eq, signatureForm_eq]
  change ((Matrix.fromBlocks g.1.val 0 0 g.2.val *ᵥ x) ∘ Sum.inl) ⬝ᵥ
      ((Matrix.fromBlocks g.1.val 0 0 g.2.val *ᵥ x) ∘ Sum.inl) -
    ((Matrix.fromBlocks g.1.val 0 0 g.2.val *ᵥ x) ∘ Sum.inr) ⬝ᵥ
      ((Matrix.fromBlocks g.1.val 0 0 g.2.val *ᵥ x) ∘ Sum.inr) = _
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  exact congrArg₂ (· - ·) (specialOrthogonal_square_sum g.1 _)
    (specialOrthogonal_square_sum g.2 _)

theorem compactAction_one (x : E[T,J]) : compactAction 1 x = x := by
  change Matrix.fromBlocks 1 0 0 1 *ᵥ x = x
  rw [Matrix.fromBlocks_one, Matrix.one_mulVec]

theorem compactAction_mul (g h : SO[T] × SO[T ⊕ J]) (x : E[T,J]) :
    compactAction (g * h) x = compactAction g (compactAction h x) := by
  change Matrix.fromBlocks (g.1.val * h.1.val) 0 0 (g.2.val * h.2.val) *ᵥ x =
    Matrix.fromBlocks g.1.val 0 0 g.2.val *ᵥ (Matrix.fromBlocks h.1.val 0 0 h.2.val *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.fromBlocks_multiply]
  simp

end ClassicalFPP.OrthogonalIsotropicGraph
