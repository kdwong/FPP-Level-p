import ClassicalFPP.IsotypicProjection
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner

/-! The domain of a compact subquotient containing a multiplicity-one type. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance domainAddGroup {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (N : Subrepresentation ρ) : AddCommGroup N.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N.toSubmodule

variable {K V M J F g : Type} [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup J] [Module ℂ J] [AddCommGroup F] [Module ℂ F]
  [LieRing g] [LieAlgebra ℂ g]

/-- A quotient of a stable subspace in a given compact realization.
The quotient is only required on its own domain. -/
structure QuotientDomain (μ : Representation ℂ K F) (ρ : Representation ℂ K V)
    (η : Representation ℂ K J) (π : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ J) where
  N : Subrepresentation ρ
  q : N.toRepresentation.IntertwiningMap η
  surj : Function.Surjective q
  contains : ∀ u : isotypic μ ρ, u.val ∈ N.toSubmodule
  faithful : Function.Injective (fun u : isotypic μ ρ ↦ q ⟨u, contains u⟩)
  stable : ∀ (a : UniversalEnvelopingAlgebra ℂ g) x, x ∈ N.toSubmodule →
    lift ℂ π a x ∈ N.toSubmodule
  intertwines : ∀ a (x : N.toSubmodule),
    q ⟨lift ℂ π a x, stable a x x.property⟩ = lift ℂ σ a (q x)

/-- The embedding and projection between the three representations
determine the required domain. Compact multiplicity one places the
entire lowest isotypic space in it. -/
theorem quotientDomain_of_maps [FiniteDimensional ℂ F]
    (μ : Representation ℂ K F) [IsIrreducible μ]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    (ξ : Representation ℂ K M) (η : Representation ℂ K J)
    (i : ξ.IntertwiningMap ρ) (hi : Function.Injective i)
    (q : ξ.IntertwiningMap η) (hq : Function.Surjective q)
    (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (β : g →ₗ⁅ℂ⁆ Module.End ℂ M)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ J)
    (hiLie : ∀ X x, i (β X x) = π X (i x))
    (hqLie : ∀ X x, q (β X x) = σ X (q x))
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1) (ho : Occurs μ η) :
    Nonempty (QuotientDomain μ ρ η π σ) := by
  let N := i.range
  let e : M ≃ₗ[ℂ] N.toSubmodule := LinearEquiv.ofInjective i.toLinearMap hi
  have he (x : N.toSubmodule) : i (e.symm x) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  let p : N.toRepresentation.IntertwiningMap η :=
    ⟨q.toLinearMap.comp e.symm.toLinearMap, fun k ↦ LinearMap.ext fun x ↦ by
      have hx : e.symm (N.toRepresentation k x) = ξ k (e.symm x) := by
        apply hi
        exact (he (N.toRepresentation k x)).trans
          ((congrArg (ρ k) (he x).symm).trans (i.isIntertwining ξ ρ k (e.symm x)).symm)
      change q (e.symm (N.toRepresentation k x)) = η k (q (e.symm x))
      rw [hx]
      exact q.isIntertwining ξ η k (e.symm x)⟩
  have hp : Function.Surjective p := hq.comp e.symm.surjective
  have hiU (a : UniversalEnvelopingAlgebra ℂ g) (x : M) :
      i (lift ℂ β a x) = lift ℂ π a (i x) :=
    SectionThree.intertwines_enveloping_lift β π i.toLinearMap hiLie a x
  have hs (a : UniversalEnvelopingAlgebra ℂ g) (x : V) (hx : x ∈ N.toSubmodule) :
      lift ℂ π a x ∈ N.toSubmodule := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨lift ℂ β a y, hiU a y⟩
  obtain ⟨f, hf⟩ := ho
  obtain ⟨hU, _, hinj⟩ := isotypic_in_subquotient_of_multiplicity_one μ ρ η N p hp hm f hf
  refine ⟨N, p, hp, fun u ↦ hU u.property, hinj, hs, ?_⟩
  intro a x
  have hx : e.symm ⟨lift ℂ π a x, hs a x x.property⟩ = lift ℂ β a (e.symm x) := by
    apply hi
    rw [he, hiU, he]
  change q (e.symm ⟨lift ℂ π a x, hs a x x.property⟩) = lift ℂ σ a (q (e.symm x))
  rw [hx]
  exact SectionThree.intertwines_enveloping_lift β σ q.toLinearMap hqLie a _

end ClassicalFPP.SectionSix
