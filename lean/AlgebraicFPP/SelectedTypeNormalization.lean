import SharedGK.Modules.Basic
import AlgebraicFPP.GenericConstituent
import AlgebraicFPP.SimpleCompactNormalization
import AlgebraicFPP.GeneratedCompact
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness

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

/-- A type of multiplicity one has the same multiplicity in every
subquotient in which it occurs. -/
theorem selected_occurs_once (S : ClassicalFPP.Representations.{0} P)
    (J : HC.{0} R.pair) (hsub : GK.IsSubquotient J.obj S)
    (μ : CompactType A₀) (ho : μ.Occurs (inCoordinates R J).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) = 1) :
    μ.OccursOnce (inCoordinates R J).coaction := by
  have hj : Representations.IsSubquotient (inCoordinates R J) S := by
    obtain ⟨W,i,p,hi,hp⟩ := hsub
    exact ⟨W,i,p,GK.injective i,GK.surjective p⟩
  letI := μ.action
  letI := S.coaction
  have hS := (restrictionHomEquiv K.complexPoints K.separating μ.action S.coaction).finrank_eq.trans hm
  exact Representations.finrank_compactHom_eq_one_of_occurring_subquotient
    R.linearReductivity μ.action hj ho hS

/-- The normalization in Theorem 3.12 follows from (D1) and (D3).
Only the sign of a nondegenerate invariant form needs to be chosen. -/
theorem positive_on_selected_type
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (S : ClassicalFPP.Representations.{0} P)
    (J : HC.{0} R.pair) (hs : Simple J) (hsub : GK.IsSubquotient J.obj S)
    (μ : CompactType A₀) (ho : μ.Occurs (inCoordinates R J).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) = 1)
    (G : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (hG : G.toForm.Nondegenerate) :
    ∃ H : (inCoordinates (P := P) R J).InvariantHermitianForm γ, H.toForm.Nondegenerate ∧
      (H.toForm = G.toForm ∨ H.toForm = -G.toForm) ∧
      ∀ v ∈ μ.isotypic (inCoordinates R J).coaction, v ≠ 0 → 0 < (H.toForm v v).re :=
  G.normalize_on_simple_type (CompactFactor.real_family K γ hreal)
    ((inCoordinates_simple R J).mp hs) hG μ ho (selected_occurs_once K S J hsub μ ho hm)

end ClassicalFPP.SectionThree
