import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationConstituentChoice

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

/-- A prescribed constituent at parameter zero extends to a choice
of constituents on the closed ray. Uniqueness up to isomorphism at
each parameter follows from constituent_of_multiplicity_one. -/
theorem choose_ray_constituents
    (h₀ : S 0 = S₀)
    (hfin : ∀ t, FiniteTypeMultiplicities (S t).coaction)
    (μ : CompactType A₀)
    (hm : ∀ t : ℂ, Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (S t).coaction)) = 1)
    (U : HC.{0} R.pair) (hs : Simple U) (hsub : GK.IsSubquotient U.obj S₀)
    (ho : μ.Occurs (inCoordinates R U).coaction) :
    ∃ J : Ray → HC.{0} R.pair, J zeroRay = U ∧ (∀ t, Simple (J t)) ∧
      (∀ t, GK.IsSubquotient (J t).obj (S (t.val : ℂ))) ∧
      (∀ t, μ.Occurs (inCoordinates R (J t)).coaction) := by
  classical
  have hex (t : Ray) : ∃ Y : HC.{0} R.pair, Simple Y ∧
      GK.IsSubquotient Y.obj (S (t.val : ℂ)) ∧ μ.Occurs (inCoordinates R Y).coaction ∧
        (t = zeroRay → Y = U) := by
    by_cases ht : t = zeroRay
    · subst t
      refine ⟨U,hs,?_,ho,fun _ ↦ rfl⟩
      simpa only [Complex.ofReal_zero, h₀] using hsub
    · obtain ⟨Y,hY,hY',hμ,_⟩ :=
        constituent_of_multiplicity_one K _ (hfin (t.val : ℂ)) μ (hm (t.val : ℂ))
      exact ⟨Y,hY,hY',hμ,fun h ↦ (ht h).elim⟩
  choose J hJ hJS hμ hinit using hex
  exact ⟨J,hinit _ rfl,hJ,hJS,hμ⟩

include ha in
/-- In an affine family it suffices to test multiplicity at the initial parameter. -/
theorem choose_affine_constituents
    (h₀ : S 0 = S₀)
    (hfin : ∀ t, FiniteTypeMultiplicities (S t).coaction)
    (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S₀.coaction)) = 1)
    (U : HC.{0} R.pair) (hs : Simple U) (hsub : GK.IsSubquotient U.obj S₀)
    (ho : μ.Occurs (inCoordinates R U).coaction) :
    ∃ J : Ray → HC.{0} R.pair, J zeroRay = U ∧ (∀ t, Simple (J t)) ∧
      (∀ t, GK.IsSubquotient (J t).obj (S (t.val : ℂ))) ∧
      (∀ t, μ.Occurs (inCoordinates R (J t)).coaction) := by
  exact choose_ray_constituents K S₀ S h₀ hfin μ
    (fun t ↦ (multiplicity_along_deformation K S₀ S ev ε z ha μ t).trans hm) U hs hsub ho

end ClassicalFPP.SectionThree
