import ClassicalFPP.SectionFiveMinusculePositive
import Mathlib.Data.Matrix.Basis

/-! Canonical symplectic coroots and the evaluation of compact row weights. -/

noncomputable section
open LieAlgebra LieModule
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "𝔤" => LieAlgebra.Symplectic.sp I ℂ
local notation "𝔥" => minusculeCartan (I := I)

def minusculeDiagonal (a : I → ℂ) : 𝔥 :=
  ⟨SectionFour.symplecticLevi (Matrix.diagonal a), minusculeCartan_diagonal a⟩

@[simp] theorem minusculeCartanCoordinate_diagonal (i : I) (a : I → ℂ) :
    minusculeCartanCoordinate i (minusculeDiagonal a) = a i := by
  simp [minusculeDiagonal, minusculeCartanCoordinate_apply, SectionFour.symplecticLevi,
    SectionFour.symplecticLeviMatrix, Matrix.fromBlocks]

theorem minusculeDifferenceRoot_bracket (i j : I) :
    ⁅minusculeDifferenceRoot i j, minusculeDifferenceRoot j i⁆ =
      (minusculeDiagonal (Pi.single i 1 - Pi.single j 1)).val := by
  change ⁅SectionFour.symplecticLevi (Matrix.single i j 1),
    SectionFour.symplecticLevi (Matrix.single j i 1)⁆ = _
  rw [← LieHom.map_lie]
  apply congrArg SectionFour.symplecticLevi
  simp only [Ring.lie_def, Matrix.single_mul_single_same, mul_one]
  simpa only [Matrix.diagonalAddMonoidHom_apply, Matrix.diagonal_single] using
    (map_sub (Matrix.diagonalAddMonoidHom I ℂ) (Pi.single i 1) (Pi.single j 1)).symm

def minusculeNegativeLongRoot (i : I) : 𝔤 :=
  ⟨Matrix.fromBlocks 0 0 ((1 / 2 : ℂ) • Matrix.single i i 1) 0, by
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule]
    change (Matrix.fromBlocks 0 0 ((1 / 2 : ℂ) • Matrix.single i i 1) 0).transpose * Matrix.J I ℂ =
      Matrix.J I ℂ * (-Matrix.fromBlocks 0 0 ((1 / 2 : ℂ) • Matrix.single i i 1) 0)
    simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_neg, Matrix.transpose_single]⟩

theorem minusculeNegativeLongRoot_cartan (a : I → ℂ) (i : I) :
    ⁅SectionFour.symplecticLevi (Matrix.diagonal a), minusculeNegativeLongRoot i⁆ =
      (-2 * a i) • minusculeNegativeLongRoot i := by
  apply Subtype.ext
  change SectionFour.symplecticLeviMatrix (Matrix.diagonal a) *
      (minusculeNegativeLongRoot i).val - (minusculeNegativeLongRoot i).val *
      SectionFour.symplecticLeviMatrix (Matrix.diagonal a) = _
  simp only [SectionFour.symplecticLeviMatrix, minusculeNegativeLongRoot,
    Matrix.fromBlocks_multiply, Matrix.diagonal_transpose, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero,
    Matrix.mul_smul, Matrix.smul_mul]
  ext p q
  cases p <;> cases q <;> rename_i j k <;>
    by_cases hj : i = j <;> by_cases hk : i = k <;>
      simp_all [Matrix.fromBlocks, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.single, eq_comm] <;> ring

theorem minusculeLongRoot_bracket (i : I) :
    ⁅minusculeLongRoot i, minusculeNegativeLongRoot i⁆ =
      (minusculeDiagonal (Pi.single i 1)).val := by
  apply Subtype.ext
  let S : Matrix I I ℂ := Matrix.single i i 1
  change Matrix.fromBlocks 0 (S + S) 0 0 * Matrix.fromBlocks 0 0 ((1 / 2 : ℂ) • S) 0 -
    Matrix.fromBlocks 0 0 ((1 / 2 : ℂ) • S) 0 * Matrix.fromBlocks 0 (S + S) 0 0 =
      Matrix.fromBlocks (Matrix.diagonal (Pi.single i 1)) 0 0
        (-(Matrix.diagonal (Pi.single i 1)).transpose)
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same, mul_one,
    Matrix.diagonal_single, Matrix.transpose_single, S]
  ext p q
  cases p <;> cases q <;> rename_i j k <;>
    by_cases hj : i = j <;> by_cases hk : i = k <;>
      simp_all [Matrix.fromBlocks, Matrix.single, eq_comm] <;> norm_num

private theorem coroot_of_bracket (α : LieModule.Weight ℂ 𝔥 𝔤) (H : 𝔥) (e f : 𝔤)
    (he : e ∈ rootSpace 𝔥 (α : 𝔥 → ℂ))
    (hf : f ∈ rootSpace 𝔥 (-(α : 𝔥 → ℂ))) (hef : ⁅e, f⁆ = H.val) (hH : α H = 2) :
    H = IsKilling.coroot α :=
  IsKilling.eq_coroot_of_mem_corootSpace_of_two α
    ((mem_corootSpace α).mpr (Submodule.subset_span ⟨e, he, f, hf, hef⟩)) hH

theorem minusculeDifference_coroot (α : (𝔥).root) (i j : I) (hij : i ≠ j)
    (hα : ∀ H : 𝔥, α.1 H = minusculeCartanCoordinate i H - minusculeCartanCoordinate j H) :
    IsKilling.coroot α.1 = minusculeDiagonal (Pi.single i 1 - Pi.single j 1) := by
  symm
  apply coroot_of_bracket α.1 _ (minusculeDifferenceRoot i j) (minusculeDifferenceRoot j i)
  · rw [show (α.1 : 𝔥 → ℂ) = fun H ↦ minusculeCartanCoordinate i H - minusculeCartanCoordinate j H
      from funext hα]
    exact weightSpace_le_genWeightSpace 𝔤 _ (minusculeDifferenceRoot_weight i j)
  · rw [show -(α.1 : 𝔥 → ℂ) = (fun H ↦ minusculeCartanCoordinate j H - minusculeCartanCoordinate i H)
      from funext fun H ↦ by simp [hα H, neg_sub]]
    exact weightSpace_le_genWeightSpace 𝔤 _ (minusculeDifferenceRoot_weight j i)
  · exact minusculeDifferenceRoot_bracket i j
  · rw [hα]
    change minusculeCartanCoordinate i (minusculeDiagonal (Pi.single i 1 - Pi.single j 1)) -
      minusculeCartanCoordinate j (minusculeDiagonal (Pi.single i 1 - Pi.single j 1)) = 2
    rw [minusculeCartanCoordinate_diagonal, minusculeCartanCoordinate_diagonal]
    norm_num [hij, hij.symm]

theorem minusculeLong_coroot (α : (𝔥).root) (i : I)
    (hα : ∀ H : 𝔥, α.1 H = 2 * minusculeCartanCoordinate i H) :
    IsKilling.coroot α.1 = minusculeDiagonal (Pi.single i 1) := by
  symm
  apply coroot_of_bracket α.1 _ (minusculeLongRoot i) (minusculeNegativeLongRoot i)
  · rw [show (α.1 : 𝔥 → ℂ) = fun H ↦ 2 * minusculeCartanCoordinate i H from funext hα]
    exact weightSpace_le_genWeightSpace 𝔤 _ (minusculeLongRoot_weight i)
  · apply weightSpace_le_genWeightSpace 𝔤 _
    apply (mem_weightSpace _ _).mpr
    intro H
    change ⁅H.val, minusculeNegativeLongRoot i⁆ = _
    rw [minusculeCartan_eq_levi H, minusculeNegativeLongRoot_cartan]
    change (-2 * minusculeCartanCoordinate i H) • _ = -(α.1 H) • _
    rw [hα]
    congr 1
    ring
  · exact minusculeLongRoot_bracket i
  · rw [hα]
    rw [minusculeCartanCoordinate_diagonal]
    simp

def minusculeRowWeight (ν : I → ℂ) : Module.Dual ℂ 𝔥 :=
  ∑ i, ν i • minusculeCartanCoordinate i

@[simp] theorem minusculeRowWeight_diagonal (ν a : I → ℂ) :
    minusculeRowWeight ν (minusculeDiagonal a) = ∑ i, ν i * a i := by
  simp only [minusculeRowWeight, LinearMap.sum_apply, LinearMap.smul_apply,
    minusculeCartanCoordinate_diagonal, smul_eq_mul]

theorem minusculeRowWeight_difference_coroot (ν : I → ℂ) (α : (𝔥).root) (i j : I) (hij : i ≠ j)
    (hα : ∀ H : 𝔥, α.1 H = minusculeCartanCoordinate i H - minusculeCartanCoordinate j H) :
    minusculeRowWeight ν (IsKilling.coroot α.1) = ν i - ν j := by
  rw [minusculeDifference_coroot α i j hij hα, minusculeRowWeight_diagonal]
  simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, eq_comm]

theorem minusculeRowWeight_long_coroot (ν : I → ℂ) (α : (𝔥).root) (i : I)
    (hα : ∀ H : 𝔥, α.1 H = 2 * minusculeCartanCoordinate i H) :
    minusculeRowWeight ν (IsKilling.coroot α.1) = ν i := by
  rw [minusculeLong_coroot α i hα, minusculeRowWeight_diagonal]
  simp [Pi.single_apply, mul_ite, eq_comm]

end ClassicalFPP.SectionFive
