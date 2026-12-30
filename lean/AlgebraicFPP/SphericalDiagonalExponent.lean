import AlgebraicFPP.SphericalBorel

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n t : ℕ}
local notation "I" => Fin (n+1)
local notation "T" => Fin t
local notation "J" => Fin (n+1) × Fin t
local notation "N" => (n+1)*t
local notation "Full" => Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ
local notation "Flat" => Matrix (Fin ((n+1)*t)) (Fin ((n+1)*t)) ℂ

variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ)

theorem normalizedExponent_diagonal [NeZero t] (ν : I → ℝ)
    (X : matrixDiagonalLie (N)) :
    normalizedExponent ((Fintype.card T : ℝ)^2) ν (Equiv.refl _)
        (blockCharacter L ((orderedLie L).symm X.val)) =
      matrixRowWeight (N) (diagonalExponent t ν) X := by
  change _ = ∑ i : Fin (N), diagonalExponent t ν i * X.val i i
  rw [← Equiv.sum_comp (lowerOrder n t)
    (fun i ↦ diagonalExponent t ν i * X.val i i), Fintype.sum_prod_type]
  unfold normalizedExponent
  rw [Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orderedLie_blockCharacter,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [diagonalExponent_block, Equiv.refl_apply]
  ring

end ClassicalFPP.SectionNine.CompactInduction
