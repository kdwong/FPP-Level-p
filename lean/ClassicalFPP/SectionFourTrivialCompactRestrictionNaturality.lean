import ClassicalFPP.SectionFourTrivialCompactFactorConstancy

noncomputable section

open Representation

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- Compact restriction commutes with changes of realization that
preserve the two inducing evaluations. -/
theorem compactRestriction_commutes_of_evaluation
    {K L U U' V V' E : Type*} [Group K] [Group L]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup E] [Module ℂ E]
    (i : L →* K) (π : Representation ℂ K U) (π' : Representation ℂ K U')
    (ρ : Representation ℂ L V) (ρ' : Representation ℂ L V')
    (R : IntertwiningMap (π.comp i) ρ) (R' : IntertwiningMap (π'.comp i) ρ')
    (A : π.Equiv π') (B : ρ.Equiv ρ')
    (ε : U →ₗ[ℂ] E) (ε' : U' →ₗ[ℂ] E) (η : V →ₗ[ℂ] E) (η' : V' →ₗ[ℂ] E)
    (hR : ∀ u, η (R u) = ε u) (hR' : ∀ u, η' (R' u) = ε' u)
    (hA : ∀ u, ε' (A u) = ε u) (hB : ∀ v, η' (B v) = η v)
    (hsep : ∀ v, (∀ k, η' (ρ' k v) = 0) → v = 0) (u : U) :
    R' (A u) = B (R u) := by
  let A₀ : IntertwiningMap (π.comp i) (π'.comp i) :=
    ⟨A.toLinearEquiv.toLinearMap, fun k ↦ A.toIntertwiningMap.isIntertwining' (i k)⟩
  let L₀ := R'.comp A₀
  let L₁ := B.toIntertwiningMap.comp R
  have hEval (u : U) : η' (L₀ u) = η' (L₁ u) :=
    (hR' (A u)).trans ((hA u).trans ((hR u).symm.trans (hB (R u)).symm))
  have hEq := compactIntertwiner_eq_of_orbit_separating_evaluation (π.comp i) ρ'
    η' hsep L₀ L₁ hEval
  exact DFunLike.congr_fun hEq u

end ClassicalFPP.SectionFour
