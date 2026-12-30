import SharedGK.Modules.Basic
import AlgebraicFPP.SubquotientOccurrence
import ClassicalFPP.RationalIsotypicExhaustion

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
open Representation CategoryTheory

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} (R : P.Presentation)
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))

variable {V : Type} [AddCommGroup V] [Module ℂ V]

include ha in
/-- A nonzero linear map on a Harish–Chandra module is nonzero on
the image of at least one simple compact representation. -/
theorem exists_compact_detection (Z : HC.{0} R.pair)
    (p : Z.obj.V →ₗ[ℂ] V) (hp : p ≠ 0) :
    ∃ (τ : CompactType A) (f : (R.action τ.action).IntertwiningMap Z.obj.compactAction),
      p.comp f.toLinearMap ≠ 0 := by
  by_contra! hn
  apply hp
  apply LinearMap.ker_eq_top.mp
  rw [← top_le_iff,← CompactType.iSup_isotypic_eq_top (inCoordinates R Z).coaction ha]
  refine iSup_le fun τ ↦ ?_
  rw [← inCoordinates_isotypic R Z τ]
  apply LinearMap.range_le_ker_iff.mpr
  apply TensorProduct.ext'
  intro f x
  exact LinearMap.congr_fun (hn τ f) x

include ha in
theorem compact_semisimple_rational {ν : Representation ℂ R.K V}
    (hr : ∃ c : RationalRepresentation A V, R.action c = ν) :
    IsSemisimpleRepresentation ν := by
  obtain ⟨c,rfl⟩ := hr
  rw [R.action_eq_points]
  apply restriction_semisimple _ _ ha c
  intro a b he
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  exact he k

end ABPTV
end ClassicalFPP
