import AlgebraicFPP.Symplectic.SymplecticAxes

/-! Maps of the two diagonal blocks of a matrix. -/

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

theorem map_diagonal_blocks {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (Y : M[J,R]) (Z : M[L,R]) :
    (fromBlocks Y 0 0 Z).map f = fromBlocks (Y.map f) 0 0 (Z.map f) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [hf,fromBlocks]

theorem mul_diagonal_blocks (Y Y' : M[J,ℂ]) (Z Z' : M[L,ℂ]) :
    fromBlocks Y 0 0 Z * fromBlocks Y' 0 0 Z' = fromBlocks (Y * Y') 0 0 (Z * Z') := by
  simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]

theorem star_diagonal_blocks (Y : M[J,ℂ]) (Z : M[L,ℂ]) :
    star (fromBlocks Y 0 0 Z) = fromBlocks (star Y) 0 0 (star Z) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.star_apply,fromBlocks]

end ClassicalFPP.SectionFive.Axes
