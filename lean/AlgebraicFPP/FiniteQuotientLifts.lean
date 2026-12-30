import AlgebraicFPP.CompactFiniteContainment

/-! Lifting a finitely generated quotient inside an admissible module. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

variable {S : GK.{0} P} {J : HC.{0} P}

/-- One finite-dimensional compact subspace of the source suffices to
generate the given Harish-Chandra quotient. -/
theorem finite_compact_lift (p : S ⟶ J.obj) (hp : Function.Surjective (GK.linear p)) :
    ∃ W : Subrepresentation S.compactAction, W.toSubmodule.FG ∧
      Function.Surjective (GK.linear (GK.inclusion (X := S) (compactSpan S W) ≫ p)) := by
  obtain ⟨s,hs,hgen⟩ := (lie_generation_iff J.obj.lieAction).mp
    ((GK.isHC_iff J.obj).mp J.property).2.2
  choose f hf using hp
  obtain ⟨W,hw,hsw⟩ := finite_compact_containment S (f '' s) (hs.image f)
  let q := GK.inclusion (X := S) (compactSpan S W) ≫ p
  refine ⟨W,hw,LinearMap.range_eq_top.mp (hgen (LinearMap.range (GK.linear q)) ?_ ?_)⟩
  · intro y hy
    exact ⟨⟨f y,le_lieHull S W (hsw ⟨y,hy,rfl⟩)⟩,hf y⟩
  · rintro Z _ ⟨v,rfl⟩
    exact ⟨(GK.submodule (X := S) (compactSpan S W)).lieAction Z v,GK.lie q Z v⟩

end ClassicalFPP.ABPTV
