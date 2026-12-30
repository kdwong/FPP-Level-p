import SharedGK.Modules.Basic
import ClassicalFPP.IsotypicProjection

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


variable {K U V W J : Type*} [Group K]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup J] [Module ℂ J]
  {ρ : Representation ℂ K V} {η : Representation ℂ K W}
  {κ : Representation ℂ K J} [IsSemisimpleRepresentation ρ]

/-- Extend the quotient map on a compact subrepresentation by complete
reducibility. Equivariance for the Lie algebra is required only on the
original subrepresentation. -/
theorem sorting_compact_extension (S : Subrepresentation ρ)
    (q : S.toRepresentation.IntertwiningMap κ) :
    ∃ Q : ρ.IntertwiningMap κ, ∀ x : S.toSubmodule, Q x = q x := by
  let j : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  letI : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  obtain ⟨f,hf⟩ := IsSemisimpleModule.extension_property
    (IntertwiningMap.equivLinearMapAsModule _ _ j) Subtype.val_injective
    (IntertwiningMap.equivLinearMapAsModule _ _ q)
  exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm f,
    fun x ↦ DFunLike.congr_fun hf x⟩

/-- In a semisimple compact representation, two invariant forms agreeing
on the full isotypic space of a fixed type agree whenever the first
argument belongs to that space. -/
theorem sorting_compact_pairing (μ : Representation ℂ K U) [IsIrreducible μ]
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hs : b.IsSymm)
    (hp : ∀ x, x ≠ 0 → 0 < (b x x).re)
    (hi : ∀ k x y, b (μ k x) (μ k y) = b x y)
    (H H' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : ∀ k x y, H (ρ k x) (ρ k y) = H x y)
    (hH' : ∀ k x y, H' (ρ k x) (ρ k y) = H' x y)
    (he : ∀ u v : isotypic μ ρ, H u v = H' u v)
    (u : isotypic μ ρ) (x : V) : H u x = H' u x := by
  obtain ⟨p,hp₀,ho⟩ := exists_sesquilinear_isotypic_projection μ ρ b hs hp hi
  have h₁ := ho H hH u x
  have h₂ := ho H' hH' u x
  rw [hp₀ u] at h₁ h₂
  exact h₁.trans ((he u (p x)).trans h₂.symm)

end ClassicalFPP.SectionThree
