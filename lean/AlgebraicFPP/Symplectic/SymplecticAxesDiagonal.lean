import AlgebraicFPP.Symplectic.SymplecticAxes

/-! Diagonal elements with respect to the two families of symplectic axes. -/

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

variable {R : Type} [CommRing R]

def index : (U) ≃ D[I] :=
  (Equiv.sumSumSumComm J J L L).trans (Equiv.sumCongr s s)

theorem blocks_apply (X : M[I,R]) (i j : U) :
    blocks s R X i j = X (index s i) (index s j) := rfl

theorem blocks_diagonal (d : D[I] → R) :
    blocks s R (diagonal d) = diagonal (d ∘ index s) := by
  ext i j
  rw [blocks_apply]
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq,diagonal_apply_eq]
    rfl
  · rw [diagonal_apply_ne _ ((index s).injective.ne h),diagonal_apply_ne _ h]

theorem blocks_paired (d e : I → R) :
    blocks s R (diagonal (Sum.elim d e)) =
      fromBlocks (diagonal (Sum.elim (d ∘ s ∘ Sum.inl) (e ∘ s ∘ Sum.inl))) 0 0
        (diagonal (Sum.elim (d ∘ s ∘ Sum.inr) (e ∘ s ∘ Sum.inr))) := by
  rw [blocks_diagonal,fromBlocks_diagonal]
  apply congrArg diagonal
  funext i
  rcases i with ((i|i)|(i|i)) <;> rfl

/-- The diagonal matrix with the prescribed entries on the first
half and their negatives on the second half. -/
def grade (w : I → ℝ) : M[I,ℂ] :=
  diagonal (Sum.elim (fun i ↦ (w i : ℂ)) (fun i ↦ -(w i : ℂ)))

theorem blocks_grade (w : I → ℝ) :
    blocks s ℂ (grade w) =
      fromBlocks (grade (w ∘ s ∘ Sum.inl)) 0 0 (grade (w ∘ s ∘ Sum.inr)) :=
  blocks_paired s _ _

theorem grade_zero : grade (0 : I → ℝ) = 0 := by
  have h : Sum.elim (fun _ : I ↦ ((0 : ℝ) : ℂ)) (fun _ : I ↦ -((0 : ℝ) : ℂ)) =
      (0 : D[I] → ℂ) := by
    funext i
    cases i <;> simp
  unfold grade
  change diagonal (Sum.elim (fun _ : I ↦ ((0 : ℝ) : ℂ))
    (fun _ : I ↦ -((0 : ℝ) : ℂ))) = _
  rw [h]
  exact Matrix.diagonal_zero

/-- Signature matrix on a symplectic space with the two halves
carrying the same signature. -/
def signature (ε : I → ℝ) : M[I,ℂ] :=
  diagonal (Sum.elim (fun i ↦ (ε i : ℂ)) (fun i ↦ (ε i : ℂ)))

theorem blocks_signature (ε : I → ℝ) :
    blocks s ℂ (signature ε) =
      fromBlocks (signature (ε ∘ s ∘ Sum.inl)) 0 0 (signature (ε ∘ s ∘ Sum.inr)) :=
  blocks_paired s _ _

theorem signature_neg (ε : I → ℝ) : signature (-ε) = -signature ε := by
  unfold signature
  rw [Matrix.diagonal_neg]
  apply congrArg diagonal
  funext i
  cases i <;> simp

end ClassicalFPP.SectionFive.Axes
