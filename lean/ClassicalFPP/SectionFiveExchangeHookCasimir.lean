import ClassicalFPP.SectionFiveExchangeCrossAction
import ClassicalFPP.SectionFiveExchangeFinite

/-! The Casimir scalar on the whole homogeneous symplectic kernel. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ

theorem exchangeCasimir_polynomial_tensor (d : ℕ)
    (t : exchangePolynomialDegree (J := ExchangeIndex) d ⊗[ℂ] V) :
    TensorProduct.map (exchangeCompactCasimir (U := P)) LinearMap.id
        (exchangeDegreeTensorInclusion d t) =
      ((d : ℂ) * (d + 4) / 2) • exchangeDegreeTensorInclusion d t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul p v =>
    change (exchangeCompactCasimir p.val ⊗ₜ[ℂ] v) =
      ((d : ℂ) * (d + 4) / 2) • (p.val ⊗ₜ[ℂ] v)
    rw [exchangeCompactCasimir_homogeneous p.val p.property, TensorProduct.smul_tmul']

theorem exchangeCasimir_defining_tensor (t : P ⊗[ℂ] V) :
    TensorProduct.map LinearMap.id (exchangeCompactCasimir (U := V)) t = (5 / 2 : ℂ) • t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul p v =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, exchangeCompactCasimir_defining,
      TensorProduct.tmul_smul]

theorem exchangeCompactCasimir_hook (d : ℕ) (w : exchangeDegreeHook (Fin 2) d) :
    exchangeCompactCasimir (exchangeDegreeTensorInclusion d w.val) =
      (((d : ℂ) * (d + 4) + 3) / 2) • exchangeDegreeTensorInclusion d w.val := by
  have hw : exchangeDegreeTensorInclusion d w.val ∈ exchangeHook (Fin 2) := w.property
  have hc := exchangeCrossCasimir_on_hook (exchangeDegreeTensorInclusion d w.val) hw
  have h := LinearMap.congr_fun (exchangeCasimir_tensor_decomposition (U := P) («V» := V))
    (exchangeDegreeTensorInclusion d w.val)
  rw [LinearMap.add_apply, LinearMap.add_apply, exchangeCasimir_polynomial_tensor,
    exchangeCasimir_defining_tensor, hc] at h
  rw [h]
  module

/-- The actual polynomial exchange has Casimir difference `d+1`,
giving the threshold `(d+1)/2` in the weight-one row of Proposition 5.3. -/
theorem exchangeModification_Casimir_difference (d : ℕ) (w : exchangeDegreeHook (Fin 2) d)
    (D : exchangeMatrix (Fin 2)) :
    exchangeCompactCasimir (exchangeModification D (exchangeDegreeTensorInclusion d w.val)) -
        exchangeModification D (exchangeCompactCasimir (exchangeDegreeTensorInclusion d w.val)) =
      ((d : ℂ) + 1) • exchangeModification D (exchangeDegreeTensorInclusion d w.val) := by
  have hd := exchangeModification_degree D d w.val
  change (exchangeModification D (exchangeDegreeTensorInclusion d w.val)).IsHomogeneous (d + 1) at hd
  rw [exchangeCompactCasimir_homogeneous _ hd, exchangeCompactCasimir_hook, map_smul]
  push_cast
  module

end ClassicalFPP.SectionFive
