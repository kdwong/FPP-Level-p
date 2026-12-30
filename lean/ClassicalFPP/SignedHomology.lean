import SharedGK.Modules.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Homology

noncomputable section

open CategoryTheory

namespace ClassicalFPP

variable {F : Type*} [Field F]

/-- Isomorphisms that intertwine the two differentials up to nonzero scalars
give an isomorphism on the middle homology group. -/
def signedHomologyIso (S T : ShortComplex (ModuleCat F)) [S.HasHomology] [T.HasHomology]
    (e₁ : S.X₁ ≃ₗ[F] T.X₁) (e₂ : S.X₂ ≃ₗ[F] T.X₂) (e₃ : S.X₃ ≃ₗ[F] T.X₃)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : ∀ x, e₂ (S.f x) = a • T.f (e₁ x))
    (hg : ∀ x, e₃ (S.g x) = b • T.g (e₂ x)) :
    S.homology ≅ T.homology := by
  let L := e₁.trans (LinearEquiv.smulOfNeZero F T.X₁ a ha)
  let R := e₃.trans (LinearEquiv.smulOfNeZero F T.X₃ b⁻¹ (inv_ne_zero hb))
  refine ShortComplex.homologyMapIso (ShortComplex.isoMk L.toModuleIso e₂.toModuleIso R.toModuleIso ?_ ?_)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change T.f (a • e₁ x) = e₂ (S.f x)
    rw [map_smul, hf]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change T.g (e₂ x) = b⁻¹ • e₃ (S.g x)
    rw [hg, smul_smul, inv_mul_cancel₀ hb, one_smul]

end ClassicalFPP

