import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Prod

/-! Products of semilinear equivalences with a common scalar homomorphism. -/

namespace ClassicalFPP.SectionFour

variable {R S : Type*} [Semiring R] [Semiring S]
  {σ : R →+* S} {σ' : S →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {M N M₁ N₁ : Type*}
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid M₁] [AddCommMonoid N₁]
  [Module R M] [Module R N] [Module S M₁] [Module S N₁]

/-- The product of two equivalences semilinear for the same scalar
homomorphism is semilinear for that homomorphism. -/
def semilinearProdCongr (e₁ : M ≃ₛₗ[σ] M₁) (e₂ : N ≃ₛₗ[σ] N₁) :
    (M × N) ≃ₛₗ[σ] (M₁ × N₁) :=
  { e₁.toAddEquiv.prodCongr e₂.toAddEquiv with
    map_smul' := fun c x ↦ Prod.ext (e₁.map_smulₛₗ c x.1) (e₂.map_smulₛₗ c x.2) }

@[simp] theorem semilinearProdCongr_apply (e₁ : M ≃ₛₗ[σ] M₁) (e₂ : N ≃ₛₗ[σ] N₁)
    (x : M × N) : semilinearProdCongr e₁ e₂ x = (e₁ x.1, e₂ x.2) := rfl

@[simp] theorem semilinearProdCongr_symm_apply (e₁ : M ≃ₛₗ[σ] M₁) (e₂ : N ≃ₛₗ[σ] N₁)
    (x : M₁ × N₁) : (semilinearProdCongr e₁ e₂).symm x = (e₁.symm x.1, e₂.symm x.2) := rfl

@[simp] theorem semilinearProdCongr_symm (e₁ : M ≃ₛₗ[σ] M₁) (e₂ : N ≃ₛₗ[σ] N₁) :
    (semilinearProdCongr e₁ e₂).symm = semilinearProdCongr e₁.symm e₂.symm := rfl

end ClassicalFPP.SectionFour
