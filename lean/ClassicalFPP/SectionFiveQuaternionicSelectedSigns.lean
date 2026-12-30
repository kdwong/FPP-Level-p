import ClassicalFPP.SectionFiveQuaternionicRationalSigns
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair

/-! The original invariant form and the two rational compact types. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct CategoryTheory.MonObj BigOperators Quaternion DirectSum

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Ray" => Set.Ici (0 : ℝ)
private abbrev origin53 : Ray := ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩

private local instance deformationDomainGroup
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N : Subrepresentation ρ) : AddCommGroup N.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N.toSubmodule

/-- The selected constituent at the origin has opposite signs on the two
rational compact types when the compact points separate the coordinate
algebra and are fixed by the real structure. -/
theorem quaternionicSelectedFamily_rationalSigns
    {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
    {K : Type} [Group K] {κ : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)}
    {S : ℝ → Representations.{0} P} {δ τ : CompactType A₀}
    (W : SelectedCompactFamily P κ S δ τ) (conjPair : PairConjugation P)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hfixed : ∀ k, conjPair.coordinate.point (κ k) = κ k)
    (hLie : ∀ z, conjPair.lie z = complexificationConjugation g₀ z) :
    ∃ F : (W.selected origin53).InvariantHermitianForm conjPair,
      F.toForm = W.form origin53 ∧ F.toForm.Nondegenerate ∧
        (∃ u : δ.isotypic (W.selected origin53).coaction, 0 < (F.toForm u u).re) ∧
        ∃ w : τ.isotypic (W.selected origin53).coaction, (F.toForm w w).re < 0 := by
  obtain ⟨hu, hw⟩ := quaternionicSelectedDeformation_signs P κ S δ τ W
  refine selectedQuotient_rationalSigns conjPair (W.selected origin53) κ hsep hfixed δ τ
    ((pointRepresentation (S 0).coaction).comp κ) (W.domain origin53) (W.quotient origin53)
    (W.domain_contains_lowest origin53) (W.form origin53) (W.form_symmetric origin53)
    (W.form_separating origin53) ?_ (W.form_invariant origin53) hu hw
  intro z x y
  have h := W.form_adjoint origin53 (UniversalEnvelopingAlgebra.ι ℂ z) x y
  simp only [complexEnvelopingAdjoint_ι, map_neg, LinearMap.neg_apply, lift_ι_apply] at h
  simpa only [hLie, map_neg] using h

end ClassicalFPP.SectionFive
