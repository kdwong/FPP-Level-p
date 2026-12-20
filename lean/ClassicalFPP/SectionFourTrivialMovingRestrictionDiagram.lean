import ClassicalFPP.SectionFourTrivialCompactFactorConstancy

noncomputable section

open Representation

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- After both compact realizations are identified by their inducing
evaluations, the restriction diagram for a common determinant twist
makes the ambient intermediate operator independent of the twist. -/
theorem compactIntermediateFactor_constant_of_twisted_restriction
    {K L I U V E E' : Type*} [Group K] [Group L]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    {U₀ V₀ : Type*} [AddCommGroup U₀] [Module ℂ U₀]
    [AddCommGroup V₀] [Module ℂ V₀]
    {S T P Q : I → Type*}
    [∀ t, AddCommGroup (S t)] [∀ t, Module ℂ (S t)]
    [∀ t, AddCommGroup (T t)] [∀ t, Module ℂ (T t)]
    [∀ t, AddCommGroup (P t)] [∀ t, Module ℂ (P t)]
    [∀ t, AddCommGroup (Q t)] [∀ t, Module ℂ (Q t)]
    (i : L →* K)
    (π₀ : Representation ℂ K U) (π₁ : Representation ℂ K V)
    (ρ₀ : Representation ℂ L U₀) (ρ₁ : Representation ℂ L V₀)
    (π : ∀ t, Representation ℂ K (S t)) (π' : ∀ t, Representation ℂ K (T t))
    (ρ : ∀ t, Representation ℂ L (P t)) (ρ' : ∀ t, Representation ℂ L (Q t))
    (e : ∀ t, π₀.Equiv (π t)) (e' : ∀ t, π₁.Equiv (π' t))
    (f : ∀ t, ρ₀.Equiv (ρ t)) (f' : ∀ t, ρ₁.Equiv (ρ' t))
    (A : ∀ t, (π t).IntertwiningMap (π' t))
    (B : ∀ t, (ρ t).IntertwiningMap (ρ' t)) (B₀ : ρ₀.IntertwiningMap ρ₁)
    (R : ∀ t, IntertwiningMap ((π t).comp i) (ρ t))
    (R' : ∀ t, IntertwiningMap ((π' t).comp i) (ρ' t))
    (ε₀ : U →ₗ[ℂ] E) (ε₁ : V →ₗ[ℂ] E')
    (η₀ : U₀ →ₗ[ℂ] E) (η₁ : V₀ →ₗ[ℂ] E')
    (ε : ∀ t, S t →ₗ[ℂ] E) (ε' : ∀ t, T t →ₗ[ℂ] E')
    (η : ∀ t, P t →ₗ[ℂ] E) (η' : ∀ t, Q t →ₗ[ℂ] E')
    (hε : ∀ t x, ε t (e t x) = ε₀ x) (hε' : ∀ t x, ε' t (e' t x) = ε₁ x)
    (hη : ∀ t x, η t (f t x) = η₀ x) (hη' : ∀ t x, η' t (f' t x) = η₁ x)
    (hR : ∀ t x, η t (R t x) = ε t x) (hR' : ∀ t x, η' t (R' t x) = ε' t x)
    (hsep : ∀ x, (∀ k, η₀ (ρ₀ k x) = 0) → x = 0)
    (hsep' : ∀ x, (∀ k, ε₁ (π₁ k x) = 0) → x = 0)
    (hB : ∀ t x, B t (f t x) = f' t (B₀ x))
    (hKS : ∀ t x, R' t (A t x) = B t (R t x)) :
    let A₀ := fun t ↦ (e' t).symm.toIntertwiningMap.comp ((A t).comp (e t).toIntertwiningMap)
    ∀ t t', A₀ t = A₀ t' := by
  intro A₀
  let R₀ (t : I) : IntertwiningMap (π₀.comp i) ρ₀ :=
    let a : IntertwiningMap (π₀.comp i) ((π t).comp i) :=
      ⟨(e t).toLinearEquiv.toLinearMap, fun k ↦ (e t).toIntertwiningMap.isIntertwining' (i k)⟩
    (f t).symm.toIntertwiningMap.comp ((R t).comp a)
  let R₁ (t : I) : IntertwiningMap (π₁.comp i) ρ₁ :=
    let a : IntertwiningMap (π₁.comp i) ((π' t).comp i) :=
      ⟨(e' t).toLinearEquiv.toLinearMap, fun k ↦ (e' t).toIntertwiningMap.isIntertwining' (i k)⟩
    (f' t).symm.toIntertwiningMap.comp ((R' t).comp a)
  apply compact_factor_constant_of_local_operator i π₀ π₁ ρ₀ ρ₁ ε₀ ε₁ η₀ η₁ hsep hsep'
    A₀ R₀ R₁ B₀
  · intro t x
    change η₀ ((f t).symm (R t (e t x))) = ε₀ x
    rw [← hη t, Representation.Equiv.apply_symm_apply, hR, hε]
  · intro t x
    change η₁ ((f' t).symm (R' t (e' t x))) = ε₁ x
    rw [← hη' t, Representation.Equiv.apply_symm_apply, hR', hε']
  · intro t x
    change (f' t).symm (R' t (e' t ((e' t).symm (A t (e t x))))) =
      B₀ ((f t).symm (R t (e t x)))
    rw [Representation.Equiv.apply_symm_apply, hKS]
    have ht := hB t ((f t).symm (R t (e t x)))
    rw [Representation.Equiv.apply_symm_apply] at ht
    rw [ht, Representation.Equiv.symm_apply_apply]

end ClassicalFPP.SectionFour
