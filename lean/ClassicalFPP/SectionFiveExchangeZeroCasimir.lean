import ClassicalFPP.SectionFiveExchangeZeroWitness
import ClassicalFPP.SectionFiveExchangeHookCasimir

/-! The actual Casimir difference for the weight-zero exchange. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ
local notation "S" => exchangePolynomialDegree (J := ExchangeIndex)

theorem exchangeCompactCasimir_natural
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    [AddCommGroup W] [Module ℂ W] [LieRingModule exchangeLie W] [LieModule ℂ exchangeLie W]
    (f : U →ₗ⁅ℂ, exchangeLie⁆ W) (u : U) :
    f (exchangeCompactCasimir u) = exchangeCompactCasimir (f u) := by
  simp only [exchangeCompactCasimir, exchangeRootPair, LinearMap.add_apply, LinearMap.smul_apply,
    pow_two, Module.End.mul_apply, LieModule.toEnd_apply_apply, map_add, map_smul, LieModuleHom.map_lie]

theorem exchangeCompactCasimir_degree (d : ℕ) (p : S d) :
    exchangeCompactCasimir p = ((d : ℂ) * (d + 4) / 2) • p := by
  apply Subtype.ext
  have h := exchangeCompactCasimir_natural ((S d).incl.restrictLie exchangeLie) p
  change (exchangeCompactCasimir p).val = exchangeCompactCasimir p.val at h
  change (exchangeCompactCasimir p).val = ((d : ℂ) * (d + 4) / 2) • p.val
  rw [h, exchangeCompactCasimir_homogeneous p.val p.property]

theorem exchangeCompactCasimir_degreeHook (d : ℕ) (w : exchangeDegreeHook (Fin 2) d) :
    exchangeCompactCasimir w = (((d : ℂ) * (d + 4) + 3) / 2) • w := by
  apply Subtype.ext
  apply exchangeDegreeTensorInclusion_injective d
  let ι := (exchangeHook (Fin 2)).incl.comp (exchangeDegreeHookInclusion (Fin 2) d)
  have h := exchangeCompactCasimir_natural ι w
  change exchangeDegreeTensorInclusion d (exchangeCompactCasimir w).val =
    exchangeCompactCasimir (exchangeDegreeTensorInclusion d w.val) at h
  change exchangeDegreeTensorInclusion d (exchangeCompactCasimir w).val =
    exchangeDegreeTensorInclusion d ((((d : ℂ) * (d + 4) + 3) / 2) • w.val)
  rw [h, exchangeCompactCasimir_hook, map_smul]

theorem exchangeZeroTransition_Casimir_difference (d : ℕ)
    (D : exchangeNoncompact (Fin 2)) (p : S d) :
    exchangeCompactCasimir (exchangeZeroTransition d (D ⊗ₜ[ℂ] p)) -
        exchangeZeroTransition d (D ⊗ₜ[ℂ] exchangeCompactCasimir p) =
      ((d : ℂ) + 4) • exchangeZeroTransition d (D ⊗ₜ[ℂ] p) := by
  have ht := exchangeCompactCasimir_degreeHook (d + 1) (exchangeZeroTransition d (D ⊗ₜ[ℂ] p))
  have hs := exchangeCompactCasimir_degree d p
  rw [ht, hs, TensorProduct.tmul_smul, map_smul]
  push_cast
  module

end ClassicalFPP.SectionFive
