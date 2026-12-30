import SharedGK.Modules.Basic
import SharedGK.Subquotients.SubquotientCriterion
import SharedGK.LowestTypes.AlgebraicActions
import SharedGK.Subquotients.JointIsotypic
import ClassicalFPP.RationalSemisimple

/-! Compact types of an algebraic subquotient. -/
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

include ha in
/-- Complete reducibility of the compact action is independent of the
finite generation and admissibility conditions. -/
theorem compact_semisimple_gk (X : GK.{0} R.pair) :
    IsSemisimpleRepresentation X.compactAction := by
  letI := R
  have h : SeparatingPointFamily fun k ↦ (R.pointsEquiv k).ofConv := by
    intro x y hxy
    apply R.separates
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    exact hxy k
  let c := Representations.coaction (P := P) (R := R) X
  rw [← Representations.action_coaction (P := P) (R := R) X,R.action_eq_points]
  exact restriction_semisimple R.pointsEquiv.toMonoidHom h ha c

private def compactMap {X Y : GK.{0} R.pair} (i : X ⟶ Y) :
    X.compactAction.IntertwiningMap Y.compactAction :=
  ⟨GK.linear i,fun k ↦ LinearMap.ext (GK.group i k)⟩

include ha in
/-- Every compact type in a subquotient occurs in the original module.
The projection is split only as a map of compact representations. -/
theorem occurs_of_gk_subquotient {X Y : GK.{0} R.pair} (h : X.IsSubquotient Y)
    (τ : CompactType A) (hτ : τ.Occurs (Representations.coaction (P := P) (R := R) X)) :
    τ.Occurs (Representations.coaction (P := P) (R := R) Y) := by
  letI := R
  obtain ⟨S,i,q,hi,hq⟩ := h
  obtain ⟨f,hf⟩ := (τ.occurs_iff_containsType (P := P) (R := R) X).mp hτ
  letI :=  (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule S.compactAction).mp
    (compact_semisimple_gk R ha S)
  let g := IntertwiningMap.equivLinearMapAsModule S.compactAction X.compactAction (compactMap R q)
  let a := IntertwiningMap.equivLinearMapAsModule (R.action τ.action) X.compactAction f
  obtain ⟨b,hb⟩ := IsSemisimpleModule.lifting_property (R := MonoidAlgebra ℂ R.K) g
    (show Function.Surjective g from GK.surjective q) a
  let u := (IntertwiningMap.equivLinearMapAsModule (R.action τ.action) S.compactAction).symm b
  apply (τ.occurs_iff_containsType (P := P) (R := R) Y).mpr
  refine ⟨(compactMap R i).comp u,fun hz ↦ hf ?_⟩
  apply LinearMap.ext
  intro v
  have hu : u v = 0 := GK.injective i ((LinearMap.congr_fun hz v).trans (map_zero (GK.linear i)).symm)
  have hqv : GK.linear q (u v) = f v := LinearMap.congr_fun hb v
  exact hqv.symm.trans ((congrArg (GK.linear q) hu).trans (map_zero _))

end ABPTV
end ClassicalFPP
