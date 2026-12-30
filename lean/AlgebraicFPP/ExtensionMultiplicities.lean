import SharedGK.Modules.Basic
import SharedGK.Subquotients.FiniteSources

/-! Compact multiplicities under extension of a rational group action. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV

open Representations

variable {J V A g : Type} [Group J] [AddCommGroup V] [Module ℂ V]
  [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

/-- For an admissible action the multiplicity space of any finite-dimensional
rational representation is finite, without a simplicity hypothesis. -/
theorem finite_intertwiners (ρ : Representation ℂ R.K V) (hρ : R.pair.group.IsRational ρ)
    (h : R.pair.group.FiniteMultiplicities ρ)
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (τ : Representation ℂ R.K U) (hτ : R.pair.group.IsRational τ) :
    Module.Finite ℂ (τ.IntertwiningMap ρ) := by
  obtain ⟨c,rfl⟩ := R.exists_coaction hρ
  obtain ⟨d,rfl⟩ := R.exists_coaction hτ
  letI := c
  letI := d
  letI := finite_hom_finite_source c ((R.multiplicities_iff c).mp h) U d
  exact Module.Finite.equiv (R.homEquiv d c)

/-- Admissibility passes to an extension along a morphism of affine groups.
Restriction embeds each intertwining space in the corresponding space for
the original group. -/
theorem finite_multiplicities_of_extension
    (G : ComplexAffineGroup J) (i : R.K →* J)
    (hi : ∀ a : G.Coord, ∃ b, ∀ k, R.pair.group.point k b = G.point (i k) a)
    (ρ : Representation ℂ R.K V) (hρ : R.pair.group.IsRational ρ)
    (h : R.pair.group.FiniteMultiplicities ρ)
    (σ : Representation ℂ J V) (hσ : ∀ k, σ (i k) = ρ k) : G.FiniteMultiplicities σ := by
  intro U _ _ _ τ ht _
  have hr : R.pair.group.IsRational (τ.comp i) := by
    refine ⟨fun u ↦ ⟨⊤,by trivial,?_⟩,?_⟩
    · change Module.Finite ℂ (⊤ : Submodule ℂ U)
      infer_instance
    intro u l
    obtain ⟨a,ha⟩ := ht.2 u l
    obtain ⟨b,hb⟩ := hi a
    exact ⟨b,fun k ↦ (hb k).trans (ha (i k))⟩
  letI := finite_intertwiners (P := P) (R := R) ρ hρ h (τ.comp i) hr
  let F : τ.IntertwiningMap σ →ₗ[ℂ] Representation.IntertwiningMap (τ.comp i) ρ :=
    { toFun := fun f ↦ ⟨f.toLinearMap,fun k ↦ LinearMap.ext fun u ↦ by
        change f (τ (i k) u) = ρ k (f u)
        rw [← hσ]
        exact LinearMap.congr_fun (f.isIntertwining' (i k)) u⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective F (fun f g e ↦ by
    ext u
    exact congrArg (fun x : Representation.IntertwiningMap (τ.comp i) ρ ↦ x u) e)

end ABPTV
end ClassicalFPP
