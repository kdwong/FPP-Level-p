import SharedGK.Modules.Basic
import AlgebraicFPP.Lemma311
import AlgebraicFPP.NormalizedOrderChange
import AlgebraicFPP.SortingMultiplicity
import AlgebraicFPP.DeformationMultiplicity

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

/-- The equality used to compute the rank of the ordered standard
operator in (5). The multiplicity-one assertion is taken on the fixed
compact picture and on the ordered module itself. -/
theorem detecting_dimension_of_change
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (μ τ : CompactType A₀) (S₀ S S' : ClassicalFPP.Representations.{0} P)
    (F : S₀.V ≃ₗ[ℂ] S.V)
    (hF : S.coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp S₀.coact)
    (J J' : HC.{0} R.pair) (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (hJ : Simple J) (hJ' : Simple J') (h : GK.IsSubquotient J.obj S)
    (h' : GK.IsSubquotient J'.obj S') (hH : H.toForm.SeparatingLeft)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S₀.coaction)) = 1)
    (hm' : letI := μ.action
           letI := S'.coaction
           Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) S'.V) = 1)
    (C : NormalizedOrderChange K μ S S' J J' H) :
    Module.finrank ℂ (τ.isotypic (inCoordinates R J).coaction) =
      Module.finrank ℂ (τ.isotypic (inCoordinates R J').coaction) := by
  letI := C.topology
  have h₁ := (moving_compact_multiplicity K S₀ S μ F hF).trans hm
  have h₂ := (restrictionHomEquiv K.complexPoints K.separating μ.action S'.coaction).finrank_eq.symm.trans hm'
  exact (lemma311 K hreal hconj μ S S' J J' H C.H' hJ hJ' h h' hH C.separating
    h₁ h₂ C.j C.j' C.hj C.hj' C.i C.i' C.hi C.hi' C.agree C.regular C.t₀ C.limit
    C.r C.r' C.hr C.hr' C.α C.α' C.hα C.hα' C.a C.b C.a' C.b' C.ha C.ha' C.f C.hf C.hU τ).2.1

end ClassicalFPP.SectionThree
