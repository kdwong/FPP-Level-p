import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourUnitaryAmbientUnitarity
import ClassicalFPP.SectionSixUnitaryComplexification

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open SectionSix Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "I" => Fin (p+q)

/-- The real diagonal matrix with the positive coordinates first. -/
def realDiagonal : Matrix I I ℝ :=
  (fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
    (-1 : Matrix (Fin q) (Fin q) ℝ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem realDiagonal_complex :
    (realDiagonal p q).map (algebraMap ℝ ℂ) = unitarySignatureMatrix p q := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [realDiagonal,unitarySignatureMatrix,unitaryBlockDiagonal,Matrix.one_apply,apply_ite]

theorem realDiagonal_star :
    star ((realDiagonal p q).map (algebraMap ℝ ℂ)) =
      (realDiagonal p q).map (algebraMap ℝ ℂ) := by
  rw [realDiagonal_complex]
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [unitarySignatureMatrix,unitaryBlockDiagonal,star_eq_conjTranspose,
      Matrix.one_apply, eq_comm]

theorem realDiagonal_square :
    (realDiagonal p q).map (algebraMap ℝ ℂ) *
      (realDiagonal p q).map (algebraMap ℝ ℂ) = 1 := by
  rw [realDiagonal_complex, SectionFour.unitarySignatureMatrix_square]

abbrev unitaryLieCoordinates :
    (ℂ ⊗[ℝ] unitarySignatureLie (realDiagonal p q)) ≃ₗ⁅ℂ⁆ Matrix I I ℂ :=
  unitaryComplexificationEquiv _ (realDiagonal_star p q) (realDiagonal_square p q)

end ABPTV.ScalarCircle
end ClassicalFPP
