import AlgebraicFPP.Symplectic.AxesCentralizer

/-! Block coordinates for real symplectic forms. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (s : J ⊕ L ≃ I)
local notation "D[" X "]" => (X ⊕ X)
local notation "M[" X "," R "]" => Matrix (D[X]) (D[X]) R
local notation "U" => D[J] ⊕ D[L]
local notation "sp[" X "]" => LieAlgebra.Symplectic.sp X ℂ

/-- The first family may exchange the two rows, reversing its signature.
The second family retains the original order of the rows. -/
structure Signs (s : J ⊕ L ≃ I) (ε : I → ℝ) (ε₁ : J → ℝ) (ε₂ : L → ℝ) : Prop where
  left : ε ∘ s ∘ Sum.inl = ε₁ ∨ ε ∘ s ∘ Sum.inl = -ε₁
  right : ε ∘ s ∘ Sum.inr = ε₂

namespace Signs

variable {s} {ε : I → ℝ} {ε₁ : J → ℝ} {ε₂ : L → ℝ} (h : Signs s ε ε₁ ε₂)
  {X : M[I,ℂ]} {Y : M[J,ℂ]} {Z : M[L,ℂ]} (he : blocks s ℂ X = fromBlocks Y 0 0 Z)

include h he in
theorem centralizer :
    signature ε * X = X * signature ε ↔
      signature ε₁ * Y = Y * signature ε₁ ∧ signature ε₂ * Z = Z * signature ε₂ := by
  rw [← (blocks s ℂ).injective.eq_iff,map_mul,map_mul,blocks_signature,h.right,he,
    central_blocks]
  rcases h.left with e|e
  · rw [e]
  · rw [e,signature_neg,Matrix.neg_mul,Matrix.mul_neg,neg_inj]

include h he in
/-- Conjugation by the signature form is unchanged if that form is
multiplied by minus one on either direct summand. -/
theorem conjugation :
    blocks s ℂ (-(signature ε) * star X * signature ε) =
      fromBlocks (-(signature ε₁) * star Y * signature ε₁) 0 0
        (-(signature ε₂) * star Z * signature ε₂) := by
  have ht : blocks s ℂ (star X) = star (blocks s ℂ X) := rfl
  have hc : star (fromBlocks Y 0 0 Z) = fromBlocks (star Y) 0 0 (star Z) := by
    ext (i|i) (j|j) <;> simp [Matrix.star_apply,fromBlocks]
  rw [map_mul,map_mul,map_neg,blocks_signature,h.right,ht,he,hc]
  rcases h.left with e|e
  · simp only [e,Matrix.fromBlocks_neg,neg_zero,fromBlocks_multiply,Matrix.zero_mul,
      Matrix.mul_zero,zero_add,add_zero]
  · simp only [e,signature_neg,Matrix.fromBlocks_neg,neg_neg,neg_zero,fromBlocks_multiply,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_neg,Matrix.neg_mul]

end Signs

end ClassicalFPP.SectionFive.Axes
