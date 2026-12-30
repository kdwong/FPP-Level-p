import ClassicalFPP.SectionSevenParity
import ClassicalFPP.CompactTypeExistence
import ClassicalFPP.ProductRationalOccurrences
import ClassicalFPP.WeaklyGoodRealization

/-! Irreducibility and the scalar endomorphism theorem for the
simultaneous Lie algebra and compact actions. In particular these
arguments do not require an action of a noncompact group on the
space of compact-finite vectors. -/

noncomputable section
open Module Representation Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W K g : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group K] [LieRing g] [LieAlgebra ℂ g]
  {ρ : Representation ℂ K V} {π : g →ₗ⁅ℂ⁆ End ℂ V}

/-- A submodule of the pair is a compact subrepresentation stable
under every infinitesimal action. -/
def JointlyIrreducible (ρ : Representation ℂ K V) (π : g →ₗ⁅ℂ⁆ End ℂ V) : Prop :=
  Nontrivial V ∧ ∀ S : Subrepresentation ρ,
    (∀ X v, v ∈ S.toSubmodule → π X v ∈ S.toSubmodule) → S = ⊥ ∨ S = ⊤

/-- The scalar endomorphism property for the pair. -/
def ScalarEndomorphisms (ρ : Representation ℂ K V) (π : g →ₗ⁅ℂ⁆ End ℂ V) : Prop :=
  ∀ f : End ℂ V, (∀ k v, f (ρ k v) = ρ k (f v)) →
    (∀ X v, f (π X v) = π X (f v)) → ∃ a : ℂ, ∀ v, f v = a • v

theorem JointlyIrreducible.scalar (h : JointlyIrreducible ρ π)
    (μ : Representation ℂ K W) [Nontrivial (μ.IntertwiningMap ρ)]
    [FiniteDimensional ℂ (μ.IntertwiningMap ρ)] : ScalarEndomorphisms ρ π := by
  intro f hc hl
  let F := f.intertwiningMap_of_isIntertwiningMap ρ ρ hc
  let S : End ℂ (μ.IntertwiningMap ρ) := IntertwiningMap.llcomp μ ρ ρ F
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue S
  obtain ⟨u, hu⟩ := ha.exists_hasEigenvector
  have hu₀ : u ≠ 0 := hu.2
  have hu' : ∃ w, u w ≠ 0 := by
    by_contra! hz
    exact hu₀ (IntertwiningMap.ext (LinearMap.ext hz))
  obtain ⟨w, hw⟩ := hu'
  let E : Subrepresentation ρ :=
    ⟨f.eigenspace a, fun k v hv ↦ by
      rw [End.mem_eigenspace_iff, hc, End.mem_eigenspace_iff.mp hv, map_smul]⟩
  have hn : E ≠ ⊥ := by
    have hx : u w ∈ E.toSubmodule := End.mem_eigenspace_iff.mpr
      (congrArg (fun z : μ.IntertwiningMap ρ ↦ z w) hu.apply_eq_smul)
    intro hz
    rw [hz] at hx
    exact hw hx
  have ht := (h.2 E (by
    intro X v hv
    have he : f v = a • v := End.mem_eigenspace_iff.mp hv
    change π X v ∈ f.eigenspace a
    rw [End.mem_eigenspace_iff, hl, he, map_smul])).resolve_left hn
  exact ⟨a, fun v ↦ End.mem_eigenspace_iff.mp
    (show v ∈ E.toSubmodule by rw [ht]; exact Submodule.mem_top)⟩

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (X : Representations.{0} P)

include hk in
theorem joint_irreducible (hi : X.IsIrreducible) :
    JointlyIrreducible ((pointRepresentation X.coaction).comp κ) X.action := by
  let _ := X.coaction
  refine ⟨hi.1, ?_⟩
  intro S hS
  let E := restrictionSubrepresentationOrderIso κ hk X.coaction
  rcases hi.2 (E.symm S) hS with he | he
  · exact .inl (E.symm.injective (he.trans E.symm.map_bot.symm))
  exact .inr (E.symm.injective (he.trans E.symm.map_top.symm))

include hk in
/-- For an irreducible Harish--Chandra module, one nonzero finite
compact multiplicity space suffices. -/
theorem joint_scalar (hi : X.IsIrreducible) (ha : X.IsHarishChandra) :
    ScalarEndomorphisms ((pointRepresentation X.coaction).comp κ) X.action := by
  let _ := X.coaction
  let _ := hi.1
  obtain ⟨μ, hm⟩ := exists_occurring_compactType X.coaction
  let _ := μ.action
  let _ := X.admissible ha μ.dim μ.action μ.simple
  let e := restrictionHomEquiv κ hk μ.action X.coaction
  let τ : Representation ℂ K (Fin μ.dim → ℂ) := (pointRepresentation μ.action).comp κ
  let σ : Representation ℂ K X.V := (pointRepresentation X.coaction).comp κ
  let _ : FiniteDimensional ℂ (τ.IntertwiningMap σ) := Module.Finite.equiv e
  obtain ⟨m, h⟩ := (compactType_occurs_iff_point_occurs κ hk μ _).mp hm
  let _ : Nontrivial (τ.IntertwiningMap σ) := ⟨m, 0, h⟩
  exact (joint_irreducible κ hk X hi).scalar τ

end ClassicalFPP.SectionSeven
