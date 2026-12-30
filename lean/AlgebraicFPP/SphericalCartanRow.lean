import AlgebraicFPP.SphericalBlockOrder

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

variable (ν : Fin (n+1) → ℝ)

/-- The differential on a single complex diagonal entry is the
normalized block exponent divided by the complex size of its block. -/
def diagonalExponent (t : ℕ) (ν : Fin (n+1) → ℝ) (k : Fin ((n+1)*t)) : ℂ :=
  let i := ((lowerOrder n t).symm k).1
  ((ν i + (t : ℝ) ^ 2 * ((n : ℝ)/2 - i.val) : ℝ) : ℂ) / (t : ℂ)

/-- The shifted row of the spherical principal series. -/
def sphericalRow (t : ℕ) (ν : Fin (n+1) → ℝ) (k : Fin ((n+1)*t)) : ℂ :=
  let x := (lowerOrder n t).symm k
  (ν x.1 : ℂ) / t + ((t : ℂ) - 1) / 2 - x.2.val

theorem diagonalExponent_block (i : I) (a : T) :
    diagonalExponent t ν (lowerOrder n t (i,a)) =
    ((ν i + (t : ℝ) ^ 2 * ((n : ℝ)/2 - i.val) : ℝ) : ℂ) / (t : ℂ) := by
  simp [diagonalExponent]

theorem sphericalRow_block (i : I) (a : T) :
    sphericalRow t ν (lowerOrder n t (i,a)) =
      (ν i : ℂ) / t + ((t : ℂ) - 1) / 2 - a.val := by
  simp [sphericalRow]

theorem real_sphericalRow (i : I) :
    sphericalRow 1 ν (lowerOrder n 1 (i,0)) = ν i := by
  rw [sphericalRow_block]
  norm_num

theorem quaternionic_sphericalRow (i : I) :
    sphericalRow 2 ν (lowerOrder n 2 (i,0)) = (ν i : ℂ)/2 + 1/2 ∧
    sphericalRow 2 ν (lowerOrder n 2 (i,1)) = (ν i : ℂ)/2 - 1/2 := by
  rw [sphericalRow_block,sphericalRow_block]
  norm_num
  ring

end ClassicalFPP.SectionNine.CompactInduction
