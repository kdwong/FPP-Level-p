import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedTypeNormalization
import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.SelectedQuotientRadical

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


/-- A Hermitian constituent carrying the distinguished compact type.
The form may have either sign on that type. -/
def HermitianOccurrence (γ : PairConjugation P)
    (S : ClassicalFPP.Representations.{0} P) (μ : CompactType A₀) : Prop :=
  ∃ Y : HC.{0} R.pair, Simple Y ∧ GK.IsSubquotient Y.obj S ∧
    μ.Occurs (inCoordinates R Y).coaction ∧
    ∃ G : (inCoordinates R Y).InvariantHermitianForm γ, G.toForm ≠ 0

/-- Under (D1), a nonzero invariant Hermitian form on one constituent
containing the prescribed compact type gives a nondegenerate form on
every realization of that constituent. -/
theorem HermitianOccurrence.form
    {S : ClassicalFPP.Representations.{0} P} {μ : CompactType A₀}
    (h : HermitianOccurrence γ S μ)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) = 1)
    (J : HC.{0} R.pair) (hs : Simple J) (hsub : GK.IsSubquotient J.obj S)
    (ho : μ.Occurs (inCoordinates R J).coaction) :
    ∃ H : (inCoordinates R J).InvariantHermitianForm γ, H.toForm.Nondegenerate := by
  obtain ⟨Y,hY,hy,hyμ,G,hG⟩ := h
  have hj : Representations.IsSubquotient (inCoordinates R J) S := by
    obtain ⟨W,i,p,hi,hp⟩ := hsub
    exact ⟨W,i,p,GK.injective i,GK.surjective p⟩
  have hj' : Representations.IsSubquotient (inCoordinates R Y) S := by
    obtain ⟨W,i,p,hi,hp⟩ := hy
    exact ⟨W,i,p,GK.injective i,GK.surjective p⟩
  letI := μ.action
  letI := S.coaction
  have hS := (restrictionHomEquiv K.complexPoints K.separating μ.action S.coaction).finrank_eq.trans hm
  have hirr := (inCoordinates_simple R J).mp hs
  obtain ⟨e⟩ := Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    R.separates R.linearReductivity hirr ((inCoordinates_simple R Y).mp hY)
    hj hj' μ.action μ.simple.2 ho hyμ hS
  refine ⟨G.pullback e.hom, Representations.InvariantHermitianForm.nondegenerate_of_irreducible_pair
    R.separates R.preservesBracket hirr _ ?_⟩
  intro hz
  apply hG
  ext v w
  obtain ⟨v,rfl⟩ := GK.surjective e.hom v
  obtain ⟨w,rfl⟩ := GK.surjective e.hom w
  exact LinearMap.congr_fun (LinearMap.congr_fun hz v) w

end ClassicalFPP.SectionThree
