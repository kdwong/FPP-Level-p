import ClassicalFPP.SectionFiveMinusculeCoroots
import TauCeti.Algebra.Lie.Sl2.Basic
import Mathlib.Algebra.Lie.DirectSum

/-! Independent long-root copies of $\mathfrak{sl}_2$ in the original symplectic Lie algebra. -/

noncomputable section
open LieAlgebra LieModule
open scoped DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "g" => LieAlgebra.Symplectic.sp I ℂ
local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "b" => TauCeti.slFinTwoBasis ℂ

/-- The standard rank-one algebra acts through the prescribed long-root triple. -/
def minusculeLineLieHom (i : I) : a →ₗ⁅ℂ⁆ g :=
  TauCeti.lieHomOfSl2Basis b
    (TauCeti.lie_slFinTwoBasis_zero_one ℂ)
    (TauCeti.lie_slFinTwoBasis_two_zero ℂ)
    (TauCeti.lie_slFinTwoBasis_two_one ℂ)
    (minusculeLongRoot i) (minusculeNegativeLongRoot i)
    (minusculeDiagonal (Pi.single i 1)).val
    (minusculeLongRoot_bracket i)
    (by simpa [minusculeDiagonal] using minusculeLongRoot_cartan (Pi.single i 1) i)
    (by simpa [minusculeDiagonal] using minusculeNegativeLongRoot_cartan (Pi.single i 1) i)

theorem minusculeLineLieHom_basis (i : I) (k : Fin 3) :
    minusculeLineLieHom i (b k) =
      ![minusculeLongRoot i, minusculeNegativeLongRoot i,
        (minusculeDiagonal (Pi.single i 1)).val] k :=
  TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ k

private def lineBlocks (i : I) (h e f : ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (h • Matrix.single i i 1) (e • Matrix.single i i 1)
    (f • Matrix.single i i 1) (-(h • Matrix.single i i 1))

private theorem lineBlocks_mul_zero (i j : I) (hij : i ≠ j) (h e f h' e' f' : ℂ) :
    lineBlocks i h e f * lineBlocks j h' e' f' = 0 := by
  simp [lineBlocks, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.single_mul_single_of_ne _ i i j hij]

private theorem line_basis_matrix (i : I) (k : Fin 3) :
    (minusculeLineLieHom i (b k)).val =
      lineBlocks i (if k = 2 then 1 else 0) (if k = 0 then 2 else 0)
        (if k = 1 then 1 / 2 else 0) := by
  rw [minusculeLineLieHom_basis]
  fin_cases k <;>
    simp [lineBlocks, minusculeLongRoot,
      minusculeNegativeLongRoot, minusculeDiagonal, SectionFour.symplecticUpper,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      SectionFour.symmetricRoot, Matrix.diagonal_single, two_smul]

/-- Distinct prescribed long-root factors commute. -/
theorem minusculeLineLieHom_commute (i j : I) (hij : i ≠ j) (X Y : a) :
    ⁅minusculeLineLieHom i X, minusculeLineLieHom j Y⁆ = 0 := by
  have hb (k l : Fin 3) : ⁅minusculeLineLieHom i (b k), minusculeLineLieHom j (b l)⁆ = 0 := by
    apply Subtype.ext
    change (minusculeLineLieHom i (b k)).val * (minusculeLineLieHom j (b l)).val -
      (minusculeLineLieHom j (b l)).val * (minusculeLineLieHom i (b k)).val = 0
    rw [line_basis_matrix, line_basis_matrix, lineBlocks_mul_zero i j hij,
      lineBlocks_mul_zero j i hij.symm, sub_self]
  have hx := congrArg (minusculeLineLieHom i) ((b).sum_repr X)
  have hy := congrArg (minusculeLineLieHom j) ((b).sum_repr Y)
  simp only [map_sum, map_smul] at hx hy
  rw [← hx, ← hy]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, hb, smul_zero, Finset.sum_const_zero]

/-- The independent rank-one factors act on all original symplectic lines. -/
def minusculeIndependentLinesLieHom : (⨁ _ : I, a) →ₗ⁅ℂ⁆ g :=
  DirectSum.toLieAlgebra g (fun i ↦ minusculeLineLieHom i)
    (fun _ _ hij X Y ↦ minusculeLineLieHom_commute _ _ hij X Y)

theorem minusculeIndependentLinesLieHom_of (i : I) (X : a) :
    minusculeIndependentLinesLieHom (DirectSum.of (fun _ : I ↦ a) i X) =
      minusculeLineLieHom i X := by
  change DirectSum.toModule ℂ I g (fun i ↦ (minusculeLineLieHom i).toLinearMap)
    (DirectSum.lof ℂ I (fun _ : I ↦ a) i X) = _
  simp only [DirectSum.toModule_lof]
  rfl

end ClassicalFPP.SectionFive
