import SharedGK.Modules.Basic
import AlgebraicFPP.GenericConstituent
import AlgebraicFPP.OrientedUniqueness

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

variable {S T : ClassicalFPP.Representations.{0} P}

/-- In two orders which agree at infinitely many points of an affine
deformation, the irreducible constituents containing the multiplicity-one
compact type are isomorphic at the original parameter. -/
theorem GenericOrder.simple_constituents_iso (μ : CompactType A₀) (h : GenericOrder S T)
    {X Y : ClassicalFPP.Representations.{0} P}
    (hx : X.IsIrreducible) (hy : Y.IsIrreducible)
    (hs : Representations.IsSubquotient X S) (ht : Representations.IsSubquotient Y T)
    (ho : μ.Occurs X.coaction) (hp : μ.Occurs Y.coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) = 1) :
    Nonempty (Y ≅ X) := by
  have hm' := (GenericOrder.compact_multiplicity K μ h).trans hm
  letI := μ.action
  letI := S.coaction
  letI := T.coaction
  have hS := (restrictionHomEquiv K.complexPoints K.separating μ.action S.coaction).finrank_eq.trans hm
  have hT := (restrictionHomEquiv K.complexPoints K.separating μ.action T.coaction).finrank_eq.trans hm'
  obtain ⟨M,N,hM,hN,hr⟩ := h
  have hx' := hs.of_generically_isomorphic (c := μ.action)
    hx R.separates R.linearReductivity μ.simple.2 ho hS hT hM hN hr
  exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    R.separates R.linearReductivity hy hx ht hx' μ.action μ.simple.2 hp ho hT

end ClassicalFPP.SectionThree
