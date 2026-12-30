import SharedGK.Modules.Basic
import ClassicalFPP.SelectedLowestTypeNormalization
import ClassicalFPP.CompactOrthogonality
import ClassicalFPP.InducedSesquilinear

/-! Normalization of an invariant form on an image along a multiplicity-one compact type. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFive.QuaternionicRay

attribute [local instance 100] LieRing.ofAssociativeRing

theorem normalized_image {K L D V W : Type} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ξ : Representation ℂ K D) [IsIrreducible ξ]
    (α : Representation ℂ K V) [IsSemisimpleRepresentation α]
    (β : Representation ℂ K W) [IsSemisimpleRepresentation β]
    (π₀ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hm : Module.finrank ℂ (Representation.IntertwiningMap ξ α) = 1)
    (B₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : B₀.IsSymm) (hp : ∀ x ≠ 0, 0 < (B₀ x x).re)
    (hi : ∀ k x y, B₀ (α k x) (α k y) = B₀ x y)
    (S : Subrepresentation α) (p : S.toRepresentation.IntertwiningMap β)
    (hsurj : Function.Surjective p)
    (hsub : ∀ u : isotypic ξ α, u.val ∈ S.toSubmodule)
    (hocc : ClassicalFPP.Occurs ξ β)
    (hform : ∃ H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, H.IsSymm ∧ H.Nondegenerate ∧
      (∀ k z z', H (β k z) (β k z') = H z z') ∧
      ∀ C z z', H (lift ℂ π₀ C z) z' =
        H z (lift ℂ π₀ (complexEnvelopingAdjoint L C) z')) :
    ∃ H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, H.IsSymm ∧ H.SeparatingLeft ∧
      (∀ k z z', H (β k z) (β k z') = H z z') ∧
      (∀ C z z', H (lift ℂ π₀ C z) z' =
        H z (lift ℂ π₀ (complexEnvelopingAdjoint L C) z')) ∧
      ∀ u w : isotypic ξ α,
        H (p ⟨u.val, hsub u⟩) (p ⟨w.val, hsub w⟩) = B₀ u.val w.val := by
  obtain ⟨H, hSymmetric, hNondegenerate, hInvariant, hAdjoint⟩ := hform
  let : InnerProductSpace.Core ℂ V := positiveHermitianCore B₀ hs hp
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  have hinner (z z' : V) : inner ℂ z z' = B₀ z z' := rfl
  obtain ⟨f, hf⟩ := hocc
  obtain ⟨hU', r, hr, hNormalized⟩ := exists_normalized_selected_lowest_type
    ξ α β hm (by simpa only [hinner] using hi) S p hsurj f hf
    H hSymmetric hNondegenerate hInvariant
  refine ⟨(r : ℂ) • H, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    intro z z'
    change (starRingEnd ℂ) ((r : ℂ) * H z z') = (r : ℂ) * H z' z
    rw [map_mul]
    have hrstar : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    rw [hrstar]
    exact congrArg (fun z : ℂ ↦ (r : ℂ) * z) (hSymmetric.eq z z')
  · intro z hz
    apply hNondegenerate.1 z
    intro z'
    have he := hz z'
    change (r : ℂ) * H z z' = 0 at he
    exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hr)
  · intro k z z'
    change (r : ℂ) * H (β k z) (β k z') = (r : ℂ) * H z z'
    rw [hInvariant]
  · intro C z z'
    change (r : ℂ) * H (lift ℂ π₀ C z) z' =
      (r : ℂ) * H z (lift ℂ π₀ (complexEnvelopingAdjoint L C) z')
    rw [hAdjoint]
  · intro u w
    simpa only [hinner] using hNormalized u w

end ClassicalFPP.SectionFive.QuaternionicRay
