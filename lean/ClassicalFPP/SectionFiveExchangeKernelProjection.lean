import ClassicalFPP.SectionFiveExchangeInvariantInsertion

/-! Equivariant projection onto the homogeneous symplectic kernel. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ

theorem exchangeContraction_degree (d : ℕ)
    (t : exchangePolynomialDegree (J := ExchangeIndex) (d + 1) ⊗[ℂ] V) :
    (exchangeContraction (exchangeSymplecticForm (Fin 2))
      (exchangeDegreeTensorInclusion (d + 1) t)).IsHomogeneous d := by
  induction t using TensorProduct.induction_on with
  | zero => simpa using isHomogeneous_zero (σ := ExchangeIndex) ℂ d
  | add x y hx hy => simpa only [map_add] using hx.add hy
  | tmul p v =>
    change (exchangeDirectionalDerivation (exchangeSymplecticForm (Fin 2)) v p.val).IsHomogeneous d
    have hh (i : ExchangeIndex) : (pderiv i p.val).IsHomogeneous d := by
      simpa only [Nat.add_sub_cancel] using p.property.pderiv (i := i)
    rw [exchangeDirectionalDerivation_symplectic]
    simp only [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    exact (((hh _).C_mul _).add ((hh _).C_mul _)).sub
      (((hh _).C_mul _).add ((hh _).C_mul _))

def exchangeHookProjection (d : ℕ) : P ⊗[ℂ] V →ₗ⁅ℂ, exchangeLie⁆ P ⊗[ℂ] V :=
  LieModuleHom.id - (1 / ((d : ℂ) + 4)) •
    exchangeInvariantInsertion.comp (exchangeSymplecticContraction (Fin 2))

@[simp] theorem exchangeHookProjection_apply (d : ℕ) (t : P ⊗[ℂ] V) :
    exchangeHookProjection d t = t - (1 / ((d : ℂ) + 4)) •
      exchangeInvariantInsertion (exchangeContraction (exchangeSymplecticForm (Fin 2)) t) := rfl

theorem exchangeHookProjection_symmetrization (d : ℕ) (t : P ⊗[ℂ] V) :
    exchangeSymmetrization (exchangeHookProjection d t) = exchangeSymmetrization t := by
  rw [exchangeHookProjection_apply, map_sub, map_smul, exchangeInvariantInsertion_symmetrization,
    smul_zero, sub_zero]

theorem exchangeHookProjection_contraction (d : ℕ)
    (t : exchangePolynomialDegree (J := ExchangeIndex) (d + 1) ⊗[ℂ] V) :
    exchangeContraction (exchangeSymplecticForm (Fin 2))
      (exchangeHookProjection d (exchangeDegreeTensorInclusion (d + 1) t)) = 0 := by
  have hn : (d : ℂ) + 4 ≠ 0 := by exact_mod_cast (by omega : d + 4 ≠ 0)
  rw [exchangeHookProjection_apply, map_sub, map_smul,
    exchangeInvariantInsertion_contraction_homogeneous _ (exchangeContraction_degree d t), smul_smul]
  simp only [one_div, inv_mul_cancel₀ hn, one_smul, sub_self]

theorem exchangeHookProjection_degree (d : ℕ)
    (t : exchangePolynomialDegree (J := ExchangeIndex) (d + 1) ⊗[ℂ] V) :
    ∃ u : exchangePolynomialDegree (J := ExchangeIndex) (d + 1) ⊗[ℂ] V,
      exchangeDegreeTensorInclusion (d + 1) u =
        exchangeHookProjection d (exchangeDegreeTensorInclusion (d + 1) t) := by
  obtain ⟨u, hu⟩ := exchangeInvariantInsertion_degree _ (exchangeContraction_degree d t)
  refine ⟨t - (1 / ((d : ℂ) + 4)) • u, ?_⟩
  simp only [map_sub, map_smul, hu, exchangeHookProjection_apply]

theorem exchangeHookProjection_fixed (d : ℕ) (t : P ⊗[ℂ] V)
    (ht : exchangeContraction (exchangeSymplecticForm (Fin 2)) t = 0) :
    exchangeHookProjection d t = t := by
  rw [exchangeHookProjection_apply, ht, map_zero, smul_zero, sub_zero]

theorem exchangeHookProjection_idempotent (d : ℕ)
    (t : exchangePolynomialDegree (J := ExchangeIndex) (d + 1) ⊗[ℂ] V) :
    exchangeHookProjection d (exchangeHookProjection d (exchangeDegreeTensorInclusion (d + 1) t)) =
      exchangeHookProjection d (exchangeDegreeTensorInclusion (d + 1) t) :=
  exchangeHookProjection_fixed d _ (exchangeHookProjection_contraction d t)

end ClassicalFPP.SectionFive
