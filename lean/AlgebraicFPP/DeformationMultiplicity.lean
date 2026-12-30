import SharedGK.Modules.Basic
import AlgebraicFPP.HCObject
import ClassicalFPP.SelectedQuotientRadical
import ClassicalFPP.CompactTypeExistence
import ClassicalFPP.RationalFinitePointMultiplicity
import AlgebraicFPP.CompactTypeIndex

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

/-- Admissibility on the selected constituent gives finite dimension
even when the operators on the standard module have a kernel. -/
theorem selected_multiplicity_finite (J : HC.{0} R.pair) (τ : CompactType A₀) :
    Module.Finite ℂ (IntertwiningMap (krep τ.action)
      (krep (inCoordinates R J).coaction)) :=
  finite_pointHom_of_rational_finiteMultiplicity (inCoordinates R J).coaction
    K.complexPoints K.separating
    (Representations.finite_compactHom (inCoordinates R J) (inCoordinates_hc R J))
    _ (krep τ.action)

/-- Positivity on the occurring lowest type rules out the zero form.
Simplicity then implies nondegeneracy. -/
theorem selected_nondegenerate (J : HC.{0} R.pair) (hs : Simple J)
    (μ : CompactType A₀) (hu : μ.Occurs (inCoordinates R J).coaction)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (hp : ∀ u : J.obj.V, u ∈ μ.isotypic (inCoordinates R J).coaction →
      u ≠ 0 → 0 < (H.toForm u u).re) :
    H.toForm.Nondegenerate := by
  apply Representations.InvariantHermitianForm.nondegenerate_of_irreducible_pair
    R.separates R.preservesBracket ((inCoordinates_simple R J).mp hs) H
  letI := μ.isotypic_nontrivial_of_occurs _ hu
  obtain ⟨v,hv⟩ := exists_ne (0 : μ.isotypic (inCoordinates R J).coaction)
  have h := hp v.val v.property (fun he ↦ hv (Subtype.ext he))
  intro hz
  rw [hz] at h
  exact (lt_irrefl (0 : ℝ)) h

end ClassicalFPP.SectionThree
