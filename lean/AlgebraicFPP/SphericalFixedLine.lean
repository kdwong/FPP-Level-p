import AlgebraicFPP.SphericalFunctions
import AlgebraicFPP.CharacterSubquotient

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

theorem spherical_ne_zero : F.spherical ≠ 0 := by
  intro h
  have he := F.spherical_value
  rw [h,map_zero] at he
  exact zero_ne_one he

/-- The fixed functions on the compact homogeneous space are precisely
the constants. -/
theorem fixed_line (x : X.V) (hx : ∀ k, X.compactAction k x = x) :
    x = F.value x • F.spherical := by
  apply F.separates
  intro k
  rw [hx,map_smul,F.fixed,map_smul,F.spherical_value,smul_eq_mul,mul_one]

include F in
/-- The constant function survives in a simple spherical Harish-Chandra
subquotient of the induced representation. -/
theorem spherical_constituent :
    ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient X ∧
      ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v := by
  have he (k : R.K) : X.compactAction k F.spherical = (1 : ℂ) • F.spherical := by
    rw [one_smul,F.fixed]
  obtain ⟨J,q,hJ,_,hne,hfixed,_,hsub⟩ := character_simple_subquotient X
    (fun _ ↦ 1) F.spherical he F.finite_multiplicities F.spherical_ne_zero
    (fun x hx ↦ ⟨F.value x,F.fixed_line x (by simpa using hx)⟩)
  exact ⟨J,hJ,hsub,_,hne,fun k ↦ (hfixed k).trans (one_smul _ _)⟩

end SectionNine.CompactInduction
end ClassicalFPP
