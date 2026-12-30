import AlgebraicFPP.FiniteQuotientLifts
import SharedGK.Subquotients.SubquotientCriterion

/-! Every Harish-Chandra subquotient of an admissible representation
is a quotient of a Harish-Chandra submodule of that representation. -/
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

theorem harishChandra_subquotient {X : GK.{0} P} {J : HC.{0} P}
    (ha : P.group.FiniteMultiplicities X.compactAction) (h : J.obj.IsSubquotient X) :
    ∃ (C : HC.{0} P) (j : C.obj ⟶ X) (q : C ⟶ J),
      Function.Injective (GK.linear j) ∧ Function.Surjective (GK.linear q.hom) := by
  obtain ⟨S,i,p,hi,hp⟩ := h
  let t : S.compactAction.IntertwiningMap X.compactAction :=
    ⟨GK.linear i,fun k ↦ LinearMap.ext (GK.group i k)⟩
  have hs := ha.of_injective t (GK.injective i)
  obtain ⟨W,hw,hq⟩ := finite_compact_lift (J := J) p (GK.surjective p)
  let C := generatedHC S W hs hw
  let j : C.obj ⟶ S := GK.inclusion (X := S) (compactSpan S W)
  have hj : Function.Injective (GK.linear j) := fun _ _ e ↦ Subtype.ext e
  exact ⟨C,j ≫ i,ObjectProperty.homMk (j ≫ p),(GK.injective i).comp hj,hq⟩

end ClassicalFPP.ABPTV
