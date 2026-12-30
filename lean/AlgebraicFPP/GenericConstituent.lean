import SharedGK.Modules.Basic
import AlgebraicFPP.GenericCompactOrder
import AlgebraicFPP.RegularExchange
import AlgebraicFPP.DeformationCompactImage
import AlgebraicFPP.HCBottomLayerInput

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

/-- A generic change of order on an affine line preserves the selected
simple constituent at the special point. Multiplicity one in the second
order follows from the common regular compact realization. -/
theorem GenericOrder.selected (μ : CompactType A₀) (h : GenericOrder S T)
    (J : HC.{0} R.pair) (hs : Simple J) (hsub : GK.IsSubquotient J.obj S)
    (ho : μ.Occurs (inCoordinates R J).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) = 1) :
    GK.IsSubquotient J.obj T ∧
      (letI := μ.action
       letI := T.coaction
       Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) T.V) = 1) := by
  have hm' := (GenericOrder.compact_multiplicity K μ h).trans hm
  letI := μ.action
  letI := S.coaction
  letI := T.coaction
  have hS := (restrictionHomEquiv K.complexPoints K.separating μ.action S.coaction).finrank_eq.trans hm
  have hT := (restrictionHomEquiv K.complexPoints K.separating μ.action T.coaction).finrank_eq.trans hm'
  refine ⟨?_,hT⟩
  obtain ⟨M,N,hM,hN,hr⟩ := h
  have hj : Representations.IsSubquotient (inCoordinates R J) S := by
    obtain ⟨W,i,p,hi,hp⟩ := hsub
    exact ⟨W,i,p,GK.injective i,GK.surjective p⟩
  obtain ⟨W,i,p,hi,hp⟩ := hj.of_generically_isomorphic (c := μ.action)
    ((inCoordinates_simple R J).mp hs) R.separates R.linearReductivity μ.simple.2 ho hS hT hM hN hr
  exact ⟨W,i,p,GK.mono_of_injective i hi,GK.epi_of_surjective p hp⟩

end ClassicalFPP.SectionThree
