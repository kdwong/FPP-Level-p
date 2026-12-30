import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixPermutationCenter
import ClassicalFPP.SectionFourMatrixShiftedCharacter

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
namespace ClassicalFPP.SectionNine
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplexFactor
variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The conjugation defining the compact real form of the matrix algebra. -/
def compactConjugation : M →ₗ⋆[ℂ] M where
  toFun X := -Xᴴ
  map_add' X Y := by simp [add_comm]
  map_smul' c X := by simp

theorem compactConjugation_bracket (X Y : M) :
    compactConjugation n ⁅X,Y⁆ = ⁅compactConjugation n X, compactConjugation n Y⁆ := by
  change -(X * Y - Y * X)ᴴ = -Xᴴ * -Yᴴ - -Yᴴ * -Xᴴ
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,neg_sub,neg_mul_neg,neg_mul_neg]

theorem compactConjugation_twice : Function.Involutive (compactConjugation n) := by
  intro X
  change -(-Xᴴ)ᴴ = X
  simp

/-- Reversal restores the strictly lower triangular subalgebra after compact conjugation. -/
def reversed (X : M) : M := Matrix.reindexLieEquiv Fin.revPerm (compactConjugation n X)

theorem reversed_apply (X : M) (i j : Fin n) :
    reversed n X i j = -star (X j.rev i.rev) := rfl

theorem reversed_lower (X : matrixLowerStrictLie n) :
    reversed n X.val ∈ matrixLowerStrictLie n := by
  intro i j hij
  rw [reversed_apply, X.property j.rev i.rev (Fin.rev_le_iff.mpr (by simpa using hij)),
    star_zero,neg_zero]

def reversedDiagonal (H : matrixDiagonalLie n) : matrixDiagonalLie n :=
  ⟨reversed n H.val, by
    intro i j hij
    rw [reversed_apply,H.property (Fin.rev_injective.ne (Ne.symm hij)),star_zero,neg_zero]⟩

theorem reversed_weight (η : Fin n → ℂ) (H : matrixDiagonalLie n) :
    matrixRowWeight n η (reversedDiagonal n H) =
      star (matrixRowWeight n (fun i ↦ -star (η i.rev)) H) := by
  change ∑ i, η i * reversed n H.val i i =
    star (∑ i, -star (η i.rev) * H.val i i)
  rw [star_sum,← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n))
    (fun i ↦ η i * reversed n H.val i i)]
  apply Finset.sum_congr rfl
  intro i _
  simp [reversed_apply, mul_comm]

theorem reversed_rho (i : Fin n) :
    matrixStandardRho n i.rev = -matrixStandardRho n i := by
  have hi : ((i.rev.val : ℕ) : ℂ) + 1 + i.val = (n : ℂ) := by
    exact_mod_cast (show i.rev.val + 1 + i.val = n by rw [Fin.val_rev]; omega)
  unfold matrixStandardRho
  linear_combination -hi

theorem reversed_shift (Λ : Fin n → ℝ) (i : Fin n) :
    -star ((Λ i.rev : ℂ) - matrixStandardRho n i.rev) =
      -(Λ i.rev : ℂ) - matrixStandardRho n i := by
  rw [reversed_rho]
  have hr : star (matrixStandardRho n i) = matrixStandardRho n i := by
    simp [matrixStandardRho,star_div₀]
  simp [hr, sub_eq_add_neg, add_comm]
end ComplexFactor

end ClassicalFPP.SectionNine
