import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedTypeNormalization
import AlgebraicFPP.OrdinaryDeformation
import AlgebraicFPP.SortingMultiplicity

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


variable (S₀ : ClassicalFPP.Representations.{0} P) (S : ℂ → ClassicalFPP.Representations.{0} P)
    {E : Type} [AddCommGroup E] [Module ℂ E] (ev : S₀.V →ₗ[ℂ] E)
    (ε : ∀ t, (S t).V →ₗ[ℂ] E) (z : Module.Dual ℂ (ℂ ⊗[ℝ] g₀))
    (ha : SectionFour.HasAffineAlgebraicAction S₀ S ev ε z)

include ha in
/-- Along an affine deformation, the compact multiplicity is
determined by the common compact representation. -/
theorem multiplicity_along_deformation (μ : CompactType A₀) (t : ℂ) :
    Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (S t).coaction)) =
      Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S₀.coaction)) := by
  obtain ⟨F, _, hF, _⟩ := ha
  exact moving_compact_multiplicity K S₀ (S t) μ (F t) (hF t)

include ha in
/-- The selected type occurs once even at parameters where the
deforming module is reducible. -/
theorem multiplicity_of_selected_constituent (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S₀.coaction)) = 1)
    (t : ℂ) (J : HC.{0} R.pair) (hsub : GK.IsSubquotient J.obj (S t))
    (ho : μ.Occurs (inCoordinates R J).coaction) :
    μ.OccursOnce (inCoordinates R J).coaction :=
  selected_occurs_once K (S t) J hsub μ ho
    ((multiplicity_along_deformation K S₀ S ev ε z ha μ t).trans hm)

end ClassicalFPP.SectionThree
