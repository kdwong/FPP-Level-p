import AlgebraicFPP.SphericalCartanRow
import AlgebraicFPP.SphericalBlockTrace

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

/-- Lie coordinates adapted to the opposite Borel of the matrix
Harish–Chandra homomorphism. -/
def orderedLie : l ≃ₗ⁅ℂ⁆ (Flat) :=
  L.trans (orderedMatrices n t).toLieEquiv

theorem orderedLie_symm (X : Flat) : L ((orderedLie L).symm X) =
    (orderedMatrices n t).symm X :=
  L.apply_symm_apply _

theorem orderedLie_lower (X : matrixLowerStrictLie (N)) :
    (orderedLie L).symm X.val ∈ upperBlocks L := by
  change L ((orderedLie L).symm X.val) ∈ triangular n T
  rw [orderedLie_symm]
  exact lowerStrict_upperBlocks X

theorem orderedLie_diagonal (X : matrixDiagonalLie (N)) :
    (orderedLie L).symm X.val ∈ upperBlocks L := by
  change L ((orderedLie L).symm X.val) ∈ triangular n T
  rw [orderedLie_symm]
  exact diagonal_upperBlocks X

theorem orderedLie_blockCharacter [NeZero t] (X : Flat) (i : I) :
    blockCharacter L ((orderedLie L).symm X) i =
      (∑ a : T, X (lowerOrder n t (i,a)) (lowerOrder n t (i,a))) / (t : ℂ) := by
  rw [blockCharacter_apply,orderedLie_symm,ActiveBlock.diagonal_apply,blockAverage,Fintype.card_fin]
  rfl

theorem orderedLie_lower_zero [NeZero t] (d : ℝ) (ν : I → ℝ)
    (σ : Equiv.Perm I) (X : matrixLowerStrictLie (N)) :
    normalizedExponent d ν σ (blockCharacter L ((orderedLie L).symm X.val)) = 0 := by
  unfold normalizedExponent
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [orderedLie_blockCharacter]
  simp only [X.property _ _ le_rfl,Finset.sum_const_zero,zero_div,mul_zero]

end ClassicalFPP.SectionNine.CompactInduction
