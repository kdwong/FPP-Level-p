import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Projection

noncomputable section

namespace ClassicalFPP

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- A complementary pair of subspaces identifies their product with the quotient
by a complementary third subspace. -/
def complementaryPairQuotientEquiv (L U V : Submodule F E)
    (hUV : Disjoint U V) (hL : IsCompl L (U ⊔ V)) :
    (U × V) ≃ₗ[F] (E ⧸ L) := by
  let s : U × V →ₗ[F] E := U.subtype.coprod V.subtype
  have hs : s.range = U ⊔ V := by
    dsimp only [s]
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
  have hi : Function.Injective s := by
    apply LinearMap.ker_eq_bot.mp
    have hd : Disjoint U.subtype.range V.subtype.range := by
      rw [Submodule.range_subtype, Submodule.range_subtype]
      exact hUV
    dsimp only [s]
    rw [LinearMap.ker_coprod_of_disjoint_range _ _ hd, Submodule.ker_subtype,
      Submodule.ker_subtype, Submodule.prod_bot]
  exact ((LinearEquiv.ofInjective s hi).trans (LinearEquiv.ofEq _ _ hs)).trans
    (L.quotientEquivOfIsCompl (U ⊔ V) hL).symm

@[simp] theorem complementaryPairQuotientEquiv_apply (L U V : Submodule F E)
    (hUV : Disjoint U V) (hL : IsCompl L (U ⊔ V)) (u : U) (v : V) :
    complementaryPairQuotientEquiv L U V hUV hL (u, v) = L.mkQ ((u : E) + (v : E)) := rfl

end ClassicalFPP
