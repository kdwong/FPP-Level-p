import ClassicalFPP.SectionFiveExchangeFinite
import ClassicalFPP.SectionFiveExchangeWitness

/-! The nonzero exchange between finite-dimensional symplectic modules. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

local notation "S" => exchangePolynomialDegree (J := ExchangeIndex)

/-- The exchange vector in `Sym^(n+1)(V) ⊗ V`. -/
def exchangeVectorFinite (n : ℕ) : S (n + 1) ⊗[ℂ] (ExchangeIndex → ℂ) :=
  ((⟨X (.inl 1) ^ (n + 1), isHomogeneous_X_pow _ _⟩ : S (n + 1)) ⊗ₜ[ℂ] exchangeA) -
    ((⟨X (.inl 0) * X (.inl 1) ^ n, by
      change ((X (Sum.inl 0) : MvPolynomial ExchangeIndex ℂ) * X (Sum.inl 1) ^ n).IsHomogeneous (n + 1)
      simpa only [Nat.add_comm] using (isHomogeneous_X ℂ (.inl 0 : ExchangeIndex)).mul
        (isHomogeneous_X_pow (R := ℂ) (.inl 1 : ExchangeIndex) n)⟩ : S (n + 1)) ⊗ₜ[ℂ] exchangeB)

theorem exchangeVectorFinite_inclusion (n : ℕ) :
    exchangeDegreeTensorInclusion (n + 1) (exchangeVectorFinite n) = exchangeVector n := by
  simp only [exchangeVectorFinite, map_sub, exchangeDegreeTensorInclusion,
    TensorProduct.LieModule.map_tmul, LieSubmodule.incl_apply, LieModuleHom.id_apply]
  rfl

theorem exchangeVectorFinite_mem (n : ℕ) :
    exchangeVectorFinite n ∈ exchangeDegreeHook (Fin 2) (n + 1) := by
  change exchangeDegreeTensorInclusion (n + 1) (exchangeVectorFinite n) ∈ exchangeHook (Fin 2)
  rw [exchangeVectorFinite_inclusion]
  exact exchangeVector_mem n

def exchangeFiniteDetector (n : ℕ) :
    exchangeNoncompact (Fin 2) ⊗[ℂ] exchangeDegreeHook (Fin 2) (n + 1) :=
  (⟨exchangeDiagonal, exchangeDiagonal_mem⟩ : exchangeNoncompact (Fin 2)) ⊗ₜ[ℂ]
    (⟨exchangeVectorFinite n, exchangeVectorFinite_mem n⟩ : exchangeDegreeHook (Fin 2) (n + 1))

theorem exchangeFiniteDetector_value (n : ℕ) :
    (exchangeFiniteTransition (Fin 2) (n + 1) (exchangeFiniteDetector n)).val =
      2 * X (.inl 0) * X (.inl 1) ^ (n + 1) := by
  change exchangeModification exchangeDiagonal
    (exchangeDegreeTensorInclusion (n + 1) (exchangeVectorFinite n)) = _
  rw [exchangeVectorFinite_inclusion, exchangeVector_modified]

/-- The finite-dimensional symplectic exchange is nonzero in every positive degree. -/
theorem exchangeFiniteTransition_ne_zero (n : ℕ) :
    exchangeFiniteTransition (Fin 2) (n + 1) ≠ 0 := by
  intro hz
  have hv : exchangeFiniteTransition (Fin 2) (n + 1) (exchangeFiniteDetector n) = 0 := by rw [hz]; rfl
  have he := congrArg Subtype.val hv
  rw [exchangeFiniteDetector_value] at he
  exact mul_ne_zero (mul_ne_zero (by norm_num) (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)) he

end ClassicalFPP.SectionFive
