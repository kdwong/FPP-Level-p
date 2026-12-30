import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianOrdinarySigns
import SharedGK.Subquotients.Subquotients
import AlgebraicFPP.Symplectic.CompactSubquotient
import ClassicalFPP.RationalCompactMultiplicityPositive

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


/-- The constituent specified by a type of multiplicity one exists
and is unique up to isomorphism. This assertion does not require
that the initial representation have finite length. -/
theorem constituent_of_multiplicity_one (S : ClassicalFPP.Representations.{0} P)
    (ha : FiniteTypeMultiplicities S.coaction)
    (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) = 1) :
    ∃ J : HC.{0} R.pair, Simple J ∧ GK.IsSubquotient J.obj S ∧
      μ.Occurs (inCoordinates R J).coaction ∧
      ∀ U : HC.{0} R.pair, Simple U → GK.IsSubquotient U.obj S →
        μ.Occurs (inCoordinates R U).coaction → Nonempty (U.obj ≅ J.obj) := by
  letI := μ.action
  letI := S.coaction
  have hS := (restrictionHomEquiv K.complexPoints K.separating μ.action S.coaction).finrank_eq.trans hm
  letI := ha μ.dim μ.action μ.simple
  have ho : μ.Occurs S.coaction :=
    (μ.occurs_iff_finrank_pos S.coaction).mpr (hS.symm ▸ Nat.zero_lt_one)
  obtain ⟨Y,hs,hsub,hY⟩ := Representations.simple_subquotient_of_occurs S R.separates μ ho
  have hhc := Representations.harishChandra_of_simple_subquotient hs hsub ha
  let J : HC.{0} R.pair := ⟨Y,Y.isHC_iff.mpr hhc⟩
  refine ⟨J,(inCoordinates_simple R J).mpr hs,?_,hY,?_⟩
  · obtain ⟨W,i,p,hi,hp⟩ := hsub
    exact ⟨W,i,p,GK.mono_of_injective i hi,GK.epi_of_surjective p hp⟩
  · intro U hU hUS hu
    have hsub' : Representations.IsSubquotient (inCoordinates R U) S := by
      obtain ⟨W,i,p,hi,hp⟩ := hUS
      exact ⟨W,i,p,GK.injective i,GK.surjective p⟩
    exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
      R.separates R.linearReductivity ((inCoordinates_simple R U).mp hU) hs
      hsub' hsub μ.action μ.simple.2 hu hY hS

end ClassicalFPP.SectionThree
