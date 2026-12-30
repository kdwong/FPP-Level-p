import SharedGK.Modules.Basic
import AlgebraicFPP.SortingCoefficient
import AlgebraicFPP.SortingCompactExtension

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

/-- Continuation on the lowest type. The intertwiner is only required
on the regular set. The equality of the coefficients after specialization
uses no continuation of a form on the simple constituent. -/
theorem sorting_continuation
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
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (H' : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hH : ∀ k x y, H (ρ k x) (ρ k y) = H x y)
    (hH' : ∀ k x y, H' (η k x) (η k y) = H' x y)
    (he : ∀ u v, H (j u) (j v) = H' (j' u) (j' v))
    (D : 𝒰) (u v : U) :
    H (j u) (π t₀ D (j v)) = H' (j' u) (π' t₀ D (j' v)) := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp ht₀
  have h₁ := sorting_coefficient_continuous r t₀ hr π A B ha D (j v) (H (j u))
  have h₂ := sorting_coefficient_continuous r' t₀ hr' π' A' B' ha' D (j' v) (H' (j' u))
  apply tendsto_nhds_unique_of_eventuallyEq
    (h₁.tendsto.mono_left (nhdsWithin_le_nhds (s := regular)))
    (h₂.tendsto.mono_left (nhdsWithin_le_nhds (s := regular)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  let f := R t ht
  let C := (H'.comp f.toLinearMap).compl₂ f.toLinearMap
  have hC (k : K) (x y : V) : C (ρ k x) (ρ k y) = C x y := by
    change H' (f (ρ k x)) (f (ρ k y)) = H' (f x) (f y)
    rw [f.isIntertwining,f.isIntertwining,hH']
  have hjf (w : U) : f (j w) = j' w := hU t ht w
  have hEq (a c : isotypic μ ρ) : H a c = C a c := by
    have hle := (isotypic_eq_range_of_multiplicity_one μ ρ j hj hm).le
    have ha₀ := hle a.property
    have hc₀ := hle c.property
    obtain ⟨x,hx⟩ := ha₀
    obtain ⟨y,hy⟩ := hc₀
    rw [← hx,← hy]
    change H (j x) (j y) = H' (f (j x)) (f (j y))
    rw [hjf,hjf,he]
  have h₃ := sorting_compact_pairing μ b hs hp hi H C hH hC hEq
    ⟨j u,⟨j ⊗ₜ[ℂ] u,rfl⟩⟩ (π t D (j v))
  change H (j u) (π t D (j v)) = H' (R t ht (j u)) (R t ht (π t D (j v))) at h₃
  rw [hR,hU,hU] at h₃
  exact h₃

end ClassicalFPP.SectionThree
