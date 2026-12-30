import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

open Representation

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- Compact equivariance and separation by translated inducing evaluation
determine an intertwiner from its inducing evaluation. -/
theorem compactIntertwiner_eq_of_orbit_separating_evaluation
    {K U V E : Type*} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K U) (σ : Representation ℂ K V)
    (ε : V →ₗ[ℂ] E) (hsep : ∀ v, (∀ k, ε (σ k v) = 0) → v = 0)
    (F G : ρ.IntertwiningMap σ) (h : ∀ u, ε (F u) = ε (G u)) : F = G := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro u
  apply sub_eq_zero.mp
  apply hsep
  intro k
  change ε (σ k (F u - G u)) = 0
  rw [map_sub, map_sub, ← F.isIntertwining, ← G.isIntertwining, h, sub_self]

/-- An ambient factor is constant in the fixed compact realization if its
normalized local operator is fixed in the local compact realization.
The two realizations are compared by the original inducing evaluations. -/
theorem compact_factor_constant_of_local_operator
    {K L S T U V E E' : Type*} [Group K] [Group L]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    (i : L →* K)
    (π : Representation ℂ K S) (π' : Representation ℂ K T)
    (σ : Representation ℂ L U) (σ' : Representation ℂ L V)
    (ε : S →ₗ[ℂ] E) (ε' : T →ₗ[ℂ] E')
    (η : U →ₗ[ℂ] E) (η' : V →ₗ[ℂ] E')
    (hsep : ∀ u, (∀ k, η (σ k u) = 0) → u = 0)
    (hsep' : ∀ x, (∀ k, ε' (π' k x) = 0) → x = 0)
    {I : Type*} (A : I → π.IntertwiningMap π')
    (R : I → IntertwiningMap (π.comp i) σ)
    (R' : I → IntertwiningMap (π'.comp i) σ')
    (B : σ.IntertwiningMap σ')
    (hR : ∀ t s, η (R t s) = ε s)
    (hR' : ∀ t s, η' (R' t s) = ε' s)
    (hKS : ∀ t s, R' t (A t s) = B (R t s)) :
    ∀ t t', A t = A t' := by
  intro t t'
  have hR₀ : R t = R t' :=
    compactIntertwiner_eq_of_orbit_separating_evaluation (π.comp i) σ η hsep
      (R t) (R t') (fun s ↦ (hR t s).trans (hR t' s).symm)
  apply compactIntertwiner_eq_of_orbit_separating_evaluation π π' ε' hsep'
  intro s
  rw [← hR' t (A t s), ← hR' t' (A t' s), hKS, hKS, hR₀]

end ClassicalFPP.SectionFour
