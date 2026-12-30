import ClassicalFPP.SectionThreeSortingSpecialization
import ClassicalFPP.LanglandsImageSigns
import ClassicalFPP.ProductRationalIsotypic
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Passage from the two compact signs to the rational selected constituent. -/

noncomputable section
open Representation ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive

private local instance quotientDomainGroup {K V : Type} [Group K]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
    (N : Subrepresentation ρ) : AddCommGroup N.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N.toSubmodule

/-- The two signs of the deformation give opposite signs on rational
isotypic spaces of the same selected constituent, with the original form.
The positive vector is the image of the given lowest vector. -/
theorem selectedQuotient_rationalSigns
    {A g K V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    [Group K] [AddCommGroup V] [Module ℂ V]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] (γ : PairConjugation P) (J : Representations.{0} P)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hfixed : ∀ k, γ.coordinate.point (ε k) = ε k)
    (δ τ : CompactType A) (ρ : Representation ℂ K V)
    (N : Subrepresentation ρ)
    (q : N.toRepresentation.IntertwiningMap ((pointRepresentation J.coaction).comp ε))
    (hj : ∀ u : isotypic ((pointRepresentation δ.action).comp ε) ρ, u.val ∈ N.toSubmodule)
    (H : J.V →ₗ⋆[ℂ] J.V →ₗ[ℂ] ℂ) (hs : H.IsSymm) (hl : H.SeparatingLeft)
    (ha : ∀ z x y, H (J.action z x) y = H x (-J.action (γ.lie z) y))
    (hk : ∀ k x y, H (((pointRepresentation J.coaction).comp ε) k x)
      (((pointRepresentation J.coaction).comp ε) k y) = H x y)
    (hpos : ∃ u : isotypic ((pointRepresentation δ.action).comp ε) ρ,
      0 < (H (q ⟨u, hj u⟩) (q ⟨u, hj u⟩)).re)
    (hneg : ∃ v : isotypic ((pointRepresentation τ.action).comp ε)
      ((pointRepresentation J.coaction).comp ε), (H v v).re < 0) :
    ∃ F : J.InvariantHermitianForm γ, F.toForm = H ∧ F.toForm.Nondegenerate ∧
      (∃ u : δ.isotypic J.coaction, 0 < (F.toForm u u).re) ∧
      ∃ v : τ.isotypic J.coaction, (F.toForm v v).re < 0 := by
  let F : J.InvariantHermitianForm γ :=
    { toForm := H
      hermitian := hs
      lieInvariant := ha
      compactInvariant := hermitian_at_complexPoints_of_fixedPoints γ.coordinate
        J.coaction H (fun k ↦ ε k) hsep hfixed hk }
  obtain ⟨u, hu⟩ := hpos
  obtain ⟨v, hv⟩ := hneg
  refine ⟨F, rfl, ⟨hl, fun x hx ↦ hl x fun y ↦ (hs.eq_iff).mpr (hx y)⟩, ?_, ?_⟩
  · have hmem : q ⟨u, hj u⟩ ∈ δ.isotypic J.coaction := by
      rw [compactType_isotypic_eq_point_isotypic ε hsep]
      exact intertwiner_mem_isotypic _ q
        (SectionThree.lowest_lift_mem_isotypic _ ρ N hj u)
    exact ⟨⟨_, hmem⟩, hu⟩
  · have hmem : v.val ∈ τ.isotypic J.coaction := by
      rw [compactType_isotypic_eq_point_isotypic ε hsep]
      exact v.property
    exact ⟨⟨_, hmem⟩, hv⟩

end ClassicalFPP.SectionFive
