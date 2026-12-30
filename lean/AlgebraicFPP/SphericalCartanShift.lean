import AlgebraicFPP.SphericalCartanRow
import ClassicalFPP.SectionFourMatrixShiftedCharacter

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

/-- The restricted half-density and the full Cartan shift differ by
the half-sum of roots inside each diagonal block. -/
theorem sphericalRow_sub_rho (t : ℕ) (ν : Fin (n+1) → ℝ) :
    (fun k ↦ sphericalRow t ν k - matrixStandardRho ((n+1)*t) k) = diagonalExponent t ν := by
  funext k
  obtain ⟨⟨i,a⟩,rfl⟩ := (lowerOrder n t).surjective k
  rw [sphericalRow_block,matrixStandardRho,lowerOrder_val,diagonalExponent_block]
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hi]
  push_cast
  field_simp
  ring

end ClassicalFPP.SectionNine.CompactInduction
