import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationMultiplicity
import ClassicalFPP.SelectedDetectingDimension
import ClassicalFPP.SectionThreeAlgebraicStandardQuotientSigns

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

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- The first step of the proof of Theorem 3.12. Both changes of order
are allowed to vary on the ray. In particular the identity of the two
ranges at an equality of parameters suffices. -/
theorem sorted_isotypic_dimension (J : Ray → HC.{0} R.pair) (τ : CompactType A₀)
    {M L : Ray → Type*} [∀ t, AddCommGroup (M t)] [∀ t, Module ℂ (M t)]
    [∀ t, AddCommGroup (L t)] [∀ t, Module ℂ (L t)]
    {M' N L' : Type*} [AddCommGroup M'] [Module ℂ M']
    [AddCommGroup N] [Module ℂ N] [AddCommGroup L'] [Module ℂ L']
    (Astd : ∀ t, M t →ₗ[ℂ] L t) (B : M' →ₗ[ℂ] N) (C : Ray → N →ₗ[ℂ] L')
    (R₁ : ∀ t, M t ≃ₗ[ℂ] M') (R₂ : ∀ t, L t ≃ₗ[ℂ] L')
    (e : ∀ t, IntertwiningMap (krep τ.action) (krep (inCoordinates R (J t)).coaction)
      ≃ₗ[ℂ] (Astd t).range)
    (hA : ∀ t, (R₂ t).toLinearMap.comp (Astd t) =
      (C t).comp (B.comp (R₁ t).toLinearMap))
    (hinj : ∀ t, Set.InjOn (C t) B.range) (t : Ray) :
    FiniteDimensional ℂ (τ.isotypic (inCoordinates R (J t)).coaction) ∧
      Module.finrank ℂ (τ.isotypic (inCoordinates R (J t)).coaction) =
        Module.finrank ℂ B.range * τ.dim := by
  have hε : SeparatingPointFamily fun k ↦ (K.complexPoints k).ofConv := K.separating
  letI := restriction_irreducible K.complexPoints hε τ.action τ.simple
  letI := selected_multiplicity_finite K (J t) τ
  rw [compactType_isotypic_eq_point_isotypic K.complexPoints hε τ
    (inCoordinates R (J t)).coaction]
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    selected_detecting_dimension_of_sorted_factorization_of_imageFinite (krep τ.action)
      (krep (inCoordinates R (J t)).coaction) (Astd t) B (C t)
      (R₁ t) (R₂ t) (e t) (hA t) (hinj t)

end ClassicalFPP.SectionThree
