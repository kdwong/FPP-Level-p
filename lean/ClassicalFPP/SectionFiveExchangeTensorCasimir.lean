import ClassicalFPP.SectionFiveExchangePolynomialCasimir

/-! The symplectic tensor Casimir and its defining factor. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

section Tensor

variable {U V : Type*} [AddCommGroup U] [Module ℂ U]
  [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
  [AddCommGroup V] [Module ℂ V] [LieRingModule exchangeLie V] [LieModule ℂ exchangeLie V]

def exchangeCrossPair (i : Fin 4) : Module.End ℂ (U ⊗[ℂ] V) :=
  TensorProduct.map (LieModule.toEnd ℂ exchangeLie U (exchangeE i))
    (LieModule.toEnd ℂ exchangeLie V (exchangeF i)) +
      TensorProduct.map (LieModule.toEnd ℂ exchangeLie U (exchangeF i))
        (LieModule.toEnd ℂ exchangeLie V (exchangeE i))

/-- The mixed term in the diagonal tensor Casimir. -/
def exchangeCrossCasimir : Module.End ℂ (U ⊗[ℂ] V) :=
  TensorProduct.map (LieModule.toEnd ℂ exchangeLie U (exchangeH 1 0))
    (LieModule.toEnd ℂ exchangeLie V (exchangeH 1 0)) +
  TensorProduct.map (LieModule.toEnd ℂ exchangeLie U (exchangeH 0 1))
    (LieModule.toEnd ℂ exchangeLie V (exchangeH 0 1)) +
  exchangeCrossPair 0 + (2 : ℂ) • exchangeCrossPair 1 +
    exchangeCrossPair 2 + (2 : ℂ) • exchangeCrossPair 3

theorem exchangeCasimir_tensor_decomposition :
    exchangeCompactCasimir (U := U ⊗[ℂ] V) =
      TensorProduct.map (exchangeCompactCasimir (U := U)) LinearMap.id +
        TensorProduct.map LinearMap.id (exchangeCompactCasimir (U := V)) +
          exchangeCrossCasimir := by
  apply TensorProduct.ext
  ext u v
  change exchangeCompactCasimir (u ⊗ₜ[ℂ] v) =
    TensorProduct.map (exchangeCompactCasimir (U := U)) LinearMap.id (u ⊗ₜ[ℂ] v) +
      TensorProduct.map LinearMap.id (exchangeCompactCasimir (U := V)) (u ⊗ₜ[ℂ] v) +
        exchangeCrossCasimir (u ⊗ₜ[ℂ] v)
  simp only [exchangeCompactCasimir, exchangeRootPair, exchangeCrossCasimir, exchangeCrossPair,
    LinearMap.add_apply, LinearMap.smul_apply, pow_two, Module.End.mul_apply,
    LieModule.toEnd_apply_apply, TensorProduct.LieModule.lie_tmul_right,
    lie_add, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  module

end Tensor

/-- The defining four-dimensional factor has scalar `5/2`. -/
theorem exchangeCompactCasimir_defining (v : ExchangeIndex → ℂ) :
    exchangeCompactCasimir v = (5 / 2 : ℂ) • v := by
  ext (i | i) <;> fin_cases i <;>
    norm_num [exchangeCompactCasimir, exchangeRootPair, pow_two, LieModule.toEnd_apply_apply,
      Module.End.mul_apply, exchangeH, exchangeCartan, exchangeE, exchangeF,
      exchangePositiveRoot, Matrix.lie_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, diagonal, single, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

end ClassicalFPP.SectionFive
