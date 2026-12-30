import AlgebraicFPP.SphericalUniqueness
import AlgebraicFPP.SphericalFixedLine
import AlgebraicFPP.SubquotientInfinitesimalCharacter

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}

namespace SectionNine.CompactInduction
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
  {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing

include F in
/-- A simple spherical Harish-Chandra module with the infinitesimal
character of the indicated principal series occurs in that series. -/
theorem subquotient_of_character [FiniteDimensional ℂ l]
    (hred : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (hc : CentralModuloCharacter P.inclusion (fun _ ↦ 0))
    (J : HC.{0} R.pair) (hJ : Simple J)
    (hχ : HasInfinitesimalCharacter X.lieAction χ)
    (hχJ : HasInfinitesimalCharacter J.obj.lieAction χ)
    (hv : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v) :
    J.obj.IsSubquotient X := by
  obtain ⟨Y,hY,hs,hu⟩ := F.spherical_constituent
  letI : P.Presentation := R
  have hy := subquotient_infinitesimalCharacter (P := P) (Y := Y.obj) (X := X) hs hχ
  obtain ⟨e⟩ := spherical_unique (P := P) hred hc Y.obj J.obj hy hχJ
    ((HC.simple_iff Y).mp hY) ((HC.simple_iff J).mp hJ) hu hv
  obtain ⟨S,i,q,hi,hq⟩ := hs
  exact ⟨S,i,q ≫ e.hom,hi,by infer_instance⟩

end SectionNine.CompactInduction
end ClassicalFPP
