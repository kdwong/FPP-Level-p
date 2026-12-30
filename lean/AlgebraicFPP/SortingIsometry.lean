import SharedGK.Modules.Basic
import AlgebraicFPP.SortingContinuation
import AlgebraicFPP.SortingCyclicPair

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

private local instance source_additive
    {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K E) (S : Subrepresentation ρ) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

open scoped MonoidAlgebra


variable {T K l U V W : Type*} [TopologicalSpace T] [Group K]
    [LieRing l] [LieAlgebra ℂ l] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {μ : Representation ℂ K U} [IsIrreducible μ]
    {ρ : Representation ℂ K V} [IsSemisimpleRepresentation ρ]
    {η : Representation ℂ K W}

local notation "𝒰" => UniversalEnvelopingAlgebra ℂ l

/-- The two simple constituents at the parameter of specialization are
isometric. Only on the cyclic span of the lowest type do the compact
maps have to intertwine the enveloping action. -/
theorem sorting_isometry_at_equality
    (j : μ.IntertwiningMap ρ) (j' : μ.IntertwiningMap η)
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1) (hj : j ≠ 0)
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hs : b.IsSymm)
    (hp : ∀ u, u ≠ 0 → 0 < (b u u).re)
    (hi : ∀ k u v, b (μ k u) (μ k v) = b u v)
    (regular : Set T) (t₀ : T) (ht₀ : t₀ ∈ closure regular)
    (r r' : T → ℝ) (hr : ContinuousAt r t₀) (hr' : ContinuousAt r' t₀)
    (π : T → 𝒰 →ₐ[ℂ] Module.End ℂ V) (π' : T → 𝒰 →ₐ[ℂ] Module.End ℂ W)
    (A B : l → Module.End ℂ V) (A' B' : l → Module.End ℂ W)
    (ha : ∀ t X, π t (ι ℂ X) = A X + (r t : ℂ) • B X)
    (ha' : ∀ t X, π' t (ι ℂ X) = A' X + (r' t : ℂ) • B' X)
    (R : ∀ t, t ∈ regular → ρ.IntertwiningMap η)
    (hR : ∀ t ht D x, R t ht (π t D x) = π' t D (R t ht x))
    (hU : ∀ t ht u, R t ht (j u) = j' u)
    {J J' : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
    {κ : Representation ℂ K J} {κ' : Representation ℂ K J'}
    (σ : l →ₗ⁅ℂ⁆ Module.End ℂ J) (σ' : l →ₗ⁅ℂ⁆ Module.End ℂ J')
    [IsSimpleModule (jointActionAlgebra κ σ) J] [IsSimpleModule (jointActionAlgebra κ' σ') J']
    (a : K → l → l)
    (hc : ∀ k X v, κ k (σ X v) = σ (a k X) (κ k v))
    (hc' : ∀ k X v, κ' k (σ' X v) = σ' (a k X) (κ' k v))
    (Q : ρ.IntertwiningMap κ) (Q' : η.IntertwiningMap κ')
    (hn : ∃ u, Q (j u) ≠ 0) (hn' : ∃ u, Q' (j' u) ≠ 0)
    (hq : ∀ D u, Q (π t₀ D (j u)) = lift ℂ σ D (Q (j u)))
    (hq' : ∀ D u, Q' (π' t₀ D (j' u)) = lift ℂ σ' D (Q' (j' u)))
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hk : ∀ k x y, H (κ k x) (κ k y) = H x y)
    (hk' : ∀ k x y, H' (κ' k x) (κ' k y) = H' x y)
    (dagger : 𝒰 → 𝒰)
    (hD : ∀ D x y, H (lift ℂ σ D x) y = H x (lift ℂ σ (dagger D) y))
    (hD' : ∀ D x y, H' (lift ℂ σ' D x) y = H' x (lift ℂ σ' (dagger D) y))
    (he : ∀ u v, H (Q (j u)) (Q (j v)) = H' (Q' (j' u)) (Q' (j' v))) :
    ∃ e : J ≃ₗ[ℂ] J', (∀ u, e (Q (j u)) = Q' (j' u)) ∧
      (∀ x y, H x y = H' (e x) (e y)) ∧
      (∀ X x, e (σ X x) = σ' X (e x)) ∧ ∀ k x, e (κ k x) = κ' k (e x) := by
  let C := (H.comp Q.toLinearMap).compl₂ Q.toLinearMap
  let C' := (H'.comp Q'.toLinearMap).compl₂ Q'.toLinearMap
  have hC (k : K) (x y : V) : C (ρ k x) (ρ k y) = C x y := by
    change H (Q (ρ k x)) (Q (ρ k y)) = H (Q x) (Q y)
    rw [Q.isIntertwining,Q.isIntertwining,hk]
  have hC' (k : K) (x y : W) : C' (η k x) (η k y) = C' x y := by
    change H' (Q' (η k x)) (Q' (η k y)) = H' (Q' x) (Q' y)
    rw [Q'.isIntertwining,Q'.isIntertwining,hk']
  refine sorting_cyclic_isometry σ σ' a hc hc' (Q.comp j) (Q'.comp j') hn hn'
    H H' hH hH' ?_
  intro D E u v
  have h := sorting_continuation j j' hm hj b hs hp hi regular t₀ ht₀
    r r' hr hr' π π' A B A' B' ha ha' R hR hU C C' hC hC' he (dagger D * E) u v
  change H (Q (j u)) (Q (π t₀ (dagger D * E) (j v))) =
    H' (Q' (j' u)) (Q' (π' t₀ (dagger D * E) (j' v))) at h
  rw [hq,hq',map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply] at h
  rw [hD,hD']
  exact h

end ClassicalFPP.SectionThree
