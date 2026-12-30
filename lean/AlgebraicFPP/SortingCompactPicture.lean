import SharedGK.Modules.Basic
import AlgebraicFPP.SortingNormalizedLift
import AlgebraicFPP.DeformationCompactImage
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

/-- The normalization of the lowest copy on an ABPTV simple subquotient
determines all of its enveloping translates in the compact picture. -/
theorem sorting_normalized_quotient
    (S : ClassicalFPP.Representations.{0} P) (J : HC.{0} R.pair)
    (h : GK.IsSubquotient J.obj S) (μ : CompactType A₀)
    (j : IntertwiningMap (krep μ.action) (krep S.coaction)) (hj : j ≠ 0)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) = 1)
    (i : IntertwiningMap (krep μ.action) (krep (inCoordinates R J).coaction)) :
    ∃ Q : IntertwiningMap (krep S.coaction) (krep (inCoordinates R J).coaction),
      (∀ u, Q (j u) = i u) ∧
      ∀ d u, Q (lift ℂ S.action d (j u)) = lift ℂ J.obj.lieAction d (Q (j u)) := by
  letI : IsSemisimpleRepresentation (krep S.coaction) :=
    restriction_semisimple K.complexPoints K.separating K.linearlyReductive S.coaction
  let F := LinearEquiv.refl ℂ S.V
  have hF : S.coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp S.coact := by
    change S.coact.comp LinearMap.id = (TensorProduct.map LinearMap.id LinearMap.id).comp S.coact
    rw [TensorProduct.map_id,LinearMap.id_comp,LinearMap.comp_id]
  have he : F.symm.lieConj.toLieHom.comp S.action = S.action := by
    ext X v
    rfl
  have hq := compact_subquotient K.complexPoints S S (inCoordinates R J) F hF h
  dsimp only at hq
  rw [he] at hq
  obtain ⟨N,q,hs,hN,ha⟩ := hq
  exact sorting_normalized_lift N q hs j hj hm i
    (lift ℂ S.action) (lift ℂ J.obj.lieAction) hN ha

end ClassicalFPP.SectionThree
