import ClassicalFPP.SectionFiveExchangeCartanProduct
import ClassicalFPP.SectionFiveExchangeFinite
import Mathlib.RingTheory.Flat.Basic

/-! The weight-zero exchange between actual finite-dimensional symplectic modules. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ
local notation "S" => exchangePolynomialDegree (J := ExchangeIndex)

theorem exchangeDegreeTensorInclusion_injective (d : ℕ) :
    Function.Injective (exchangeDegreeTensorInclusion (J := ExchangeIndex) d) := by
  change Function.Injective (((S d).incl.toLinearMap).rTensor V)
  exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

def exchangeZeroTransitionTensorLinear (d : ℕ) :
    exchangeNoncompact (Fin 2) ⊗[ℂ] S d →ₗ[ℂ] S (d + 1) ⊗[ℂ] V :=
  LinearMap.codRestrictOfInjective (exchangeZeroTransitionRaw d).toLinearMap
    (exchangeDegreeTensorInclusion (d + 1)).toLinearMap (exchangeDegreeTensorInclusion_injective (d + 1))
    (fun t ↦ LinearMap.mem_range.mpr (exchangeZeroTransitionRaw_degree d t))

@[simp] theorem exchangeZeroTransitionTensor_inclusion (d : ℕ)
    (t : exchangeNoncompact (Fin 2) ⊗[ℂ] S d) :
    exchangeDegreeTensorInclusion (d + 1) (exchangeZeroTransitionTensorLinear d t) =
      exchangeZeroTransitionRaw d t := by
  exact LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ t

def exchangeZeroTransitionTensor (d : ℕ) :
    exchangeNoncompact (Fin 2) ⊗[ℂ] S d →ₗ⁅ℂ, exchangeLie⁆ S (d + 1) ⊗[ℂ] V where
  __ := exchangeZeroTransitionTensorLinear d
  map_lie' {M} {t} := by
    apply exchangeDegreeTensorInclusion_injective (d + 1)
    let ι := (exchangeDegreeTensorInclusion (J := ExchangeIndex) (d + 1)).restrictLie exchangeLie
    change ι (exchangeZeroTransitionTensorLinear d ⁅M, t⁆) = ι ⁅M, exchangeZeroTransitionTensorLinear d t⁆
    rw [ι.map_lie]
    change exchangeDegreeTensorInclusion (d + 1) (exchangeZeroTransitionTensorLinear d ⁅M, t⁆) =
      ⁅M, exchangeDegreeTensorInclusion (d + 1) (exchangeZeroTransitionTensorLinear d t)⁆
    rw [exchangeZeroTransitionTensor_inclusion, exchangeZeroTransitionTensor_inclusion]
    exact (exchangeZeroTransitionRaw d).map_lie M t

def exchangeZeroTransition (d : ℕ) :
    exchangeNoncompact (Fin 2) ⊗[ℂ] S d →ₗ⁅ℂ, exchangeLie⁆ exchangeDegreeHook (Fin 2) (d + 1) :=
  LieModuleHom.codRestrict (exchangeDegreeHook (Fin 2) (d + 1)) (exchangeZeroTransitionTensor d) (by
    intro t
    change exchangeDegreeTensorInclusion (d + 1) (exchangeZeroTransitionTensorLinear d t) ∈ exchangeHook (Fin 2)
    rw [exchangeZeroTransitionTensor_inclusion]
    exact exchangeZeroTransitionRaw_mem d t)

@[simp] theorem exchangeZeroTransition_inclusion (d : ℕ)
    (t : exchangeNoncompact (Fin 2) ⊗[ℂ] S d) :
    exchangeDegreeTensorInclusion (d + 1) (exchangeZeroTransition d t).val =
      exchangeZeroTransitionRaw d t := exchangeZeroTransitionTensor_inclusion d t

end ClassicalFPP.SectionFive
