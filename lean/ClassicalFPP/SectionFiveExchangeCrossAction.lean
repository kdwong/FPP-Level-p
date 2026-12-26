import ClassicalFPP.SectionFiveExchangeCrossCasimir

/-! The mixed Casimir on the simultaneous kernel of multiplication and contraction. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
open SplitSymplecticEnd (definingDerivation definingPolynomialAction)

local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ

theorem exchangeCrossCasimir_coordinates (t : P ⊗[ℂ] V) (i : ExchangeIndex) :
    exchangeCoordinate i (exchangeCrossCasimir t) =
      pderiv i (exchangeSymmetrization t) - exchangeCoordinate i t -
        exchangeJVariable i * exchangeContraction (exchangeSymplecticForm (Fin 2)) t := by
  have hpol (M : exchangeLie) (q : P) : ⁅M, q⁆ = definingDerivation M.val q := rfl
  have hvec (M : exchangeLie) (v : V) : ⁅M, v⁆ = M.val *ᵥ v := rfl
  have hDadd (M N : exchangeMatrix (Fin 2)) :
      definingDerivation (M + N) = definingDerivation M + definingDerivation N :=
    definingPolynomialAction.map_add M N
  have hDsub (M N : exchangeMatrix (Fin 2)) :
      definingDerivation (M - N) = definingDerivation M - definingDerivation N :=
    definingPolynomialAction.map_sub M N
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]; ring
  | tmul p v =>
    simp only [exchangeCrossCasimir, exchangeCrossPair, LinearMap.add_apply, LinearMap.smul_apply,
      TensorProduct.map_tmul, LieModule.toEnd_apply_apply, hpol, hvec, map_add, map_smul,
      exchangeCoordinate_tmul, exchangeSymmetrization_tmul, exchangeContraction_tmul,
      exchangeH_matrix, one_smul, zero_smul, add_zero, zero_add,
      exchangeE, exchangeF, exchangePositiveRoot,
      Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_single,
      hDadd, hDsub, SplitSymplecticEnd.definingDerivation_matrixUnit,
      exchangeDirectionalDerivation_symplectic, exchange_linearPolynomial_eq,
      Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rcases i with i | i <;> fin_cases i <;>
      norm_num [exchangeJVariable, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.single, Pi.single_apply, smul_eq_C_mul,
        pderiv_mul, pderiv_C_mul, pderiv_X, map_ofNat, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem exchangeCrossCasimir_on_hook (t : P ⊗[ℂ] V) (ht : t ∈ exchangeHook (Fin 2)) :
    exchangeCrossCasimir t = -t := by
  change exchangeSymmetrization t = 0 ∧
    exchangeContraction (exchangeSymplecticForm (Fin 2)) t = 0 at ht
  apply (TensorProduct.piScalarRight ℂ ℂ P ExchangeIndex).injective
  funext i
  change exchangeCoordinate i (exchangeCrossCasimir t) = exchangeCoordinate i (-t)
  rw [exchangeCrossCasimir_coordinates, ht.1, ht.2, map_zero, map_neg]
  simp

end ClassicalFPP.SectionFive
