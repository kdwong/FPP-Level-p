import ClassicalFPP.SectionFiveExchangeZeroCasimir
import Mathlib.Tactic.Ring

/-! The partial trace and the compact Casimir in the original exchange algebra.

These identities concern the specified four-dimensional defining space.
The final assertion states explicitly the evaluation formula to which the
Casimir calculation applies. Revised after the first source examination.
-/

noncomputable section
open LieAlgebra LieModule Matrix
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

local notation "Mat" => exchangeMatrix (Fin 2)
local notation "p" => exchangeNoncompact (Fin 2)

/-- The trace on the first quaternionic line, in the original ordered
complex coordinates. In particular, its value on `exchangeDiagonal` is two. -/
def exchangeFirstPlaneTrace : Mat →ₗ[ℂ] ℂ :=
  (LinearMap.proj (.inl 0) : (ExchangeIndex → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.proj (.inl 0) : Mat →ₗ[ℂ] (ExchangeIndex → ℂ)) +
    (LinearMap.proj (.inr 0) : (ExchangeIndex → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.proj (.inr 0) : Mat →ₗ[ℂ] (ExchangeIndex → ℂ))

@[simp] private theorem exchangeFirstPlaneTrace_apply (Y : Mat) :
    exchangeFirstPlaneTrace Y = Y (.inl 0) (.inl 0) + Y (.inr 0) (.inr 0) := rfl

/-- Contraction of the mixed Casimir with the specified partial trace. -/
def exchangeTraceGradient (Y : Mat) : exchangeLie :=
  exchangeFirstPlaneTrace ⁅(exchangeH 1 0).val, Y⁆ • exchangeH 1 0 +
    exchangeFirstPlaneTrace ⁅(exchangeH 0 1).val, Y⁆ • exchangeH 0 1 +
    (exchangeFirstPlaneTrace ⁅(exchangeE 0).val, Y⁆ • exchangeF 0 +
      exchangeFirstPlaneTrace ⁅(exchangeF 0).val, Y⁆ • exchangeE 0) +
    (2 : ℂ) • (exchangeFirstPlaneTrace ⁅(exchangeE 1).val, Y⁆ • exchangeF 1 +
      exchangeFirstPlaneTrace ⁅(exchangeF 1).val, Y⁆ • exchangeE 1) +
    (exchangeFirstPlaneTrace ⁅(exchangeE 2).val, Y⁆ • exchangeF 2 +
      exchangeFirstPlaneTrace ⁅(exchangeF 2).val, Y⁆ • exchangeE 2) +
    (2 : ℂ) • (exchangeFirstPlaneTrace ⁅(exchangeE 3).val, Y⁆ • exchangeF 3 +
      exchangeFirstPlaneTrace ⁅(exchangeF 3).val, Y⁆ • exchangeE 3)

private theorem exchangeTraceGradient_matrix_of_selfAdjoint (Y : Mat)
    (hY : Y.transpose * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * Y) :
    (exchangeTraceGradient Y).val = ⁅Y, exchangeDiagonal⁆ := by
  have hA (i j : Fin 2) : Y (.inl j) (.inl i) = Y (.inr i) (.inr j) := by
    have h := congrFun (congrFun hY (.inl i)) (.inr j)
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] using h
  have hB : Y (.inl 1) (.inr 0) = -Y (.inl 0) (.inr 1) := by
    have h := congrFun (congrFun hY (.inr 0)) (.inr 1)
    simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      neg_eq_iff_eq_neg] using h
  have hC : Y (.inr 1) (.inl 0) = -Y (.inr 0) (.inl 1) := by
    simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two] using
      congrFun (congrFun hY (.inl 0)) (.inl 1)
  have hH (u v : ℂ) : exchangeFirstPlaneTrace ⁅(exchangeH u v).val, Y⁆ = 0 := by
    simp [exchangeFirstPlaneTrace_apply, exchangeH, exchangeCartan, Ring.lie_def,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.diagonal, Matrix.of_apply] <;> ring
  have hE (i : Fin 4) : exchangeFirstPlaneTrace ⁅(exchangeE i).val, Y⁆ =
      (match i with
      | 0 => -Y (.inl 0) (.inl 1) - Y (.inr 1) (.inr 0)
      | 1 => 0
      | 2 => Y (.inr 1) (.inl 0) - Y (.inr 0) (.inl 1)
      | 3 => 0) := by
    fin_cases i <;>
      simp [exchangeFirstPlaneTrace_apply, exchangeE, exchangePositiveRoot,
        Ring.lie_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single, Matrix.of_apply] <;> ring
  have hF (i : Fin 4) : exchangeFirstPlaneTrace ⁅(exchangeF i).val, Y⁆ =
      (match i with
      | 0 => Y (.inl 1) (.inl 0) + Y (.inr 0) (.inr 1)
      | 1 => 0
      | 2 => Y (.inl 1) (.inr 0) - Y (.inl 0) (.inr 1)
      | 3 => 0) := by
    fin_cases i <;>
      simp [exchangeFirstPlaneTrace_apply, exchangeF, exchangePositiveRoot,
        Ring.lie_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.single, Matrix.of_apply] <;> ring
  simp only [exchangeTraceGradient, hH, hE, hF, zero_smul, zero_add, add_zero]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [exchangeE, exchangeF, exchangePositiveRoot, exchangeDiagonal, Ring.lie_def,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.single,
      Matrix.diagonal, Matrix.one_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Sum.inl_ne_inr, Sum.inr_ne_inl, hA 0 1, hA 1 0, hB, hC] <;> ring

/-- The contracted Casimir is twice the compact part in the upper
parabolic decomposition of a symplectic self-adjoint matrix. -/
theorem exchangeTraceGradient_matrix (Y : p) :
    (exchangeTraceGradient Y.val).val = ⁅Y.val, exchangeDiagonal⁆ :=
  exchangeTraceGradient_matrix_of_selfAdjoint Y.val
    ((mem_selfAdjointMatricesSubmodule (Matrix.J (Fin 2) ℂ) Y.val).mp Y.property.1)

private theorem exchangeFirstPlaneTrace_casimir_matrix (Y : Mat) :
    exchangeFirstPlaneTrace (exchangeCompactCasimir Y) =
      4 * exchangeFirstPlaneTrace Y - 2 * Y.trace := by
  simp [exchangeFirstPlaneTrace_apply, exchangeCompactCasimir, exchangeRootPair,
    pow_two, Module.End.mul_apply, LieModule.toEnd_apply_apply, Ring.lie_def,
    exchangeH, exchangeCartan, exchangeE, exchangeF, exchangePositiveRoot,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_two, Matrix.single, Matrix.diagonal, Matrix.one_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul] <;> ring

/-- The partial trace has the Casimir eigenvalue four on the specified
traceless symplectic self-adjoint matrices. -/
theorem exchangeFirstPlaneTrace_casimir (Y : p) :
    exchangeFirstPlaneTrace (exchangeCompactCasimir Y).val =
      4 * exchangeFirstPlaneTrace Y.val := by
  have hi : (exchangeCompactCasimir Y).val = exchangeCompactCasimir Y.val :=
    exchangeCompactCasimir_natural (exchangeNoncompact (Fin 2)).incl Y
  have htr : Y.val.trace = 0 := Y.property.2
  rw [hi, exchangeFirstPlaneTrace_casimir_matrix, htr, mul_zero, sub_zero]

section Coefficient
variable {U Z : Type*} [AddCommGroup U] [Module ℂ U]
  [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Multiplication of the coefficient map by the original partial trace. -/
def exchangeTraceCoefficient (F : U →ₗ[ℂ] Z) : (p ⊗[ℂ] U) →ₗ[ℂ] Z :=
  (TensorProduct.lid ℂ Z).toLinearMap.comp
    (TensorProduct.map
      (exchangeFirstPlaneTrace.comp (exchangeNoncompact (Fin 2)).incl.toLinearMap) F)

@[simp] theorem exchangeTraceCoefficient_tmul (F : U →ₗ[ℂ] Z) (Y : p) (u : U) :
    exchangeTraceCoefficient F (Y ⊗ₜ[ℂ] u) = exchangeFirstPlaneTrace Y.val • F u := by
  simp only [exchangeTraceCoefficient, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lid_tmul] <;> rfl

/-- The established tensor-Casimir identity gives the complete coefficient
formula, including the compact part of the upper parabolic decomposition. -/
theorem exchangeTraceCoefficient_casimir_difference (F : U →ₗ[ℂ] Z) (Y : p) (u : U) :
    exchangeTraceCoefficient F
        (exchangeCompactCasimir (Y ⊗ₜ[ℂ] u) - Y ⊗ₜ[ℂ] exchangeCompactCasimir u) =
      (4 * exchangeFirstPlaneTrace Y.val) • F u + F ⁅exchangeTraceGradient Y.val, u⁆ := by
  have hcross : exchangeTraceCoefficient F (exchangeCrossCasimir (Y ⊗ₜ[ℂ] u)) =
      F ⁅exchangeTraceGradient Y.val, u⁆ := by
    simp only [exchangeCrossCasimir, exchangeCrossPair, LinearMap.add_apply,
      LinearMap.smul_apply, TensorProduct.map_tmul, LieModule.toEnd_apply_apply,
      map_add, map_smul, exchangeTraceCoefficient_tmul, exchangeTraceGradient,
      add_lie, smul_lie] <;> rfl
  have hcas := LinearMap.congr_fun
    (exchangeCasimir_tensor_decomposition (U := p) (V := U)) (Y ⊗ₜ[ℂ] u)
  calc
    _ = exchangeFirstPlaneTrace (exchangeCompactCasimir Y).val • F u +
        exchangeTraceCoefficient F (exchangeCrossCasimir (Y ⊗ₜ[ℂ] u)) := by
      rw [hcas]
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_sub, map_add, exchangeTraceCoefficient_tmul]
      module
    _ = _ := by rw [exchangeFirstPlaneTrace_casimir, hcross]

/-- An evaluation satisfying the explicit parabolic-plus-compact formula
has transition coefficient `r + (cT-cU)/2` on any prescribed compact
constituent. The evaluation formula is an explicit hypothesis. -/
theorem exchangeTraceCoefficient_transition
    (F : U →ₗ[ℂ] Z) (r cU cT : ℂ) (L : (p ⊗[ℂ] U) →ₗ[ℂ] Z)
    (hL : ∀ (Y : p) (u : U), L (Y ⊗ₜ[ℂ] u) =
      ((r + 2) * exchangeFirstPlaneTrace Y.val) • F u +
        (1 / 2 : ℂ) • F ⁅exchangeTraceGradient Y.val, u⁆)
    (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (j : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    L (j t) = (r + (cT - cU) / 2) • exchangeTraceCoefficient F (j t) := by
  let M := exchangeTraceCoefficient F
  have hform : L = r • M + (1 / 2 : ℂ) •
      (M.comp exchangeCompactCasimir -
        M.comp (TensorProduct.map LinearMap.id (exchangeCompactCasimir (U := U)))) := by
    apply TensorProduct.ext'
    intro Y u
    have hd := exchangeTraceCoefficient_casimir_difference F Y u
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    dsimp only [M]
    rw [hL, exchangeTraceCoefficient_tmul, ← map_sub, hd]
    module
  have hright (v : p ⊗[ℂ] U) :
      TensorProduct.map LinearMap.id (exchangeCompactCasimir (U := U)) v = cU • v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul Y u => simp only [TensorProduct.map_tmul, LinearMap.id_apply, hU,
        TensorProduct.tmul_smul]
  have hj : exchangeCompactCasimir (j t) = cT • j t := by
    rw [← exchangeCompactCasimir_natural j t, hT, map_smul]
  rw [hform]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, hj, hright, map_smul]
  module

end Coefficient
end ClassicalFPP.SectionFive
