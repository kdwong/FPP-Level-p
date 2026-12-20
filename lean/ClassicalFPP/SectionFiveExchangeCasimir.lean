import ClassicalFPP.SectionFiveExchangeHighestWeight

/-! The actual symplectic Casimir on the two exchange highest vectors. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

abbrev exchangeLie := exchangeSymplecticLie (Fin 2)

def exchangeH (u v : ℂ) : exchangeLie := ⟨exchangeCartan u v, exchangeCartan_mem u v⟩
def exchangeE (i : Fin 4) : exchangeLie := ⟨exchangePositiveRoot i, exchangePositiveRoot_mem i⟩

theorem exchangeNegativeRoot_mem (i : Fin 4) :
    (exchangePositiveRoot i).transpose ∈ exchangeLie := by
  apply (mem_skewAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) _).mpr
  change (exchangePositiveRoot i).transpose.transpose * Matrix.J (Fin 2) ℂ =
    Matrix.J (Fin 2) ℂ * (-(exchangePositiveRoot i).transpose)
  fin_cases i <;> ext (j | j) (k | k) <;> fin_cases j <;> fin_cases k <;>
    norm_num [exchangePositiveRoot, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, single, fromBlocks, Matrix.one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]

def exchangeF (i : Fin 4) : exchangeLie :=
  ⟨(exchangePositiveRoot i).transpose, exchangeNegativeRoot_mem i⟩

def exchangeCoroot : Fin 4 → ℂ × ℂ
  | 0 => (1, -1)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, 0)

theorem exchangeH_linear (u v : ℂ) : exchangeH u v = u • exchangeH 1 0 + v • exchangeH 0 1 := by
  apply Subtype.ext
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [exchangeH, exchangeCartan, diagonal]

theorem exchangeH_matrix (u v : ℂ) : (exchangeH u v).val =
    u • (single (.inl 1) (.inl 1) 1 - single (.inr 1) (.inr 1) 1) +
      v • (single (.inl 0) (.inl 0) 1 - single (.inr 0) (.inr 0) 1) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [exchangeH, exchangeCartan, diagonal, single, Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem exchange_root_bracket (i : Fin 4) :
    ⁅exchangeE i, exchangeF i⁆ = exchangeH (exchangeCoroot i).1 (exchangeCoroot i).2 := by
  apply Subtype.ext
  change exchangePositiveRoot i * (exchangePositiveRoot i).transpose -
      (exchangePositiveRoot i).transpose * exchangePositiveRoot i = _
  fin_cases i <;> ext (j | j) (k | k) <;> fin_cases j <;> fin_cases k <;>
    norm_num [exchangePositiveRoot, exchangeH, exchangeCartan, exchangeCoroot, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, single, diagonal, Sum.inl_ne_inr, Sum.inr_ne_inl]

section Casimir

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [LieRingModule exchangeLie U]
  [LieModule ℂ exchangeLie U]

def exchangeRootPair (i : Fin 4) : Module.End ℂ U :=
  LieModule.toEnd ℂ exchangeLie U (exchangeE i) * LieModule.toEnd ℂ exchangeLie U (exchangeF i) +
    LieModule.toEnd ℂ exchangeLie U (exchangeF i) * LieModule.toEnd ℂ exchangeLie U (exchangeE i)

/-- The quadratic symplectic root expression in the manuscript normalization. -/
def exchangeCompactCasimir : Module.End ℂ U :=
  (1 / 2 : ℂ) • ((LieModule.toEnd ℂ exchangeLie U (exchangeH 1 0)) ^ 2 +
    (LieModule.toEnd ℂ exchangeLie U (exchangeH 0 1)) ^ 2) +
      (1 / 2 : ℂ) • exchangeRootPair 0 + exchangeRootPair 1 +
      (1 / 2 : ℂ) • exchangeRootPair 2 + exchangeRootPair 3

theorem exchangeCompactCasimir_highest (A B : ℂ) (w : U)
    (hA : ⁅exchangeH 1 0, w⁆ = A • w) (hB : ⁅exchangeH 0 1, w⁆ = B • w)
    (hE : ∀ i, ⁅exchangeE i, w⁆ = 0) :
    exchangeCompactCasimir w = ((A * (A + 4) + B * (B + 2)) / 2) • w := by
  have hEF (i : Fin 4) : ⁅exchangeE i, ⁅exchangeF i, w⁆⁆ =
      ((exchangeCoroot i).1 * A + (exchangeCoroot i).2 * B) • w := by
    rw [leibniz_lie, hE i, lie_zero, add_zero, exchange_root_bracket, exchangeH_linear,
      add_lie, smul_lie, smul_lie, hA, hB, smul_smul, smul_smul, ← add_smul]
  simp only [exchangeCompactCasimir, exchangeRootPair, LinearMap.add_apply,
    LinearMap.smul_apply, pow_two, Module.End.mul_apply, LieModule.toEnd_apply_apply,
    hEF, hE, lie_zero, add_zero, hA, hB, lie_smul, exchangeCoroot]
  module

end Casimir

theorem exchangeVector_Casimir (n : ℕ) :
    exchangeCompactCasimir (exchangeVector n) =
      ((((n : ℂ) + 1) * (n + 5) + 3) / 2) • exchangeVector n := by
  have hA : ⁅exchangeH 1 0, exchangeVector n⁆ = ((n : ℂ) + 1) • exchangeVector n := by
    change ⁅exchangeCartan 1 0, exchangeVector n⁆ = _
    simpa using exchangeVector_cartan n 1 0
  have hB : ⁅exchangeH 0 1, exchangeVector n⁆ = (1 : ℂ) • exchangeVector n := by
    change ⁅exchangeCartan 0 1, exchangeVector n⁆ = _
    simpa using exchangeVector_cartan n 0 1
  convert exchangeCompactCasimir_highest _ _ (exchangeVector n) hA hB
    (exchangeVector_positive n) using 1; congr 1; ring

end ClassicalFPP.SectionFive
