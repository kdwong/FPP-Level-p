import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvaluationOnto
import AlgebraicFPP.PlaneBijectiveAction
import ClassicalFPP.OrdinaryCompactLeviRestriction

/-! Irreducibility when the induction leaves the compact subgroup unchanged. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open TauCeti.Comodule

variable (N : NormalizedData P M)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (ν : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} M)
    (hν : ν.value.val = 1) (h : N.MeetsCompact)

local notation "S" => (N.parameterFunctor ν hb).obj Z
local notation "ev" => N.parameterEvaluation hb ν Z
local notation "r" => N.parabolicData.compact.coordinate

include hν h in
theorem same_compact_bijective (hr : Function.Bijective (r)) : Function.Bijective (ev) := by
  refine ⟨?_,evaluation_onto N hb ν Z hν h hr.2⟩
  intro v w hv
  apply sub_eq_zero.mp
  apply N.parameterEvaluation_separating_compact_translates hb Z h.1 (MonoidHom.id _)
    (fun a b hab ↦ hP.separates a b (fun p ↦ hab (WithConv.toConv p))) ν
  intro k
  let e := AlgEquiv.ofBijective (r).toAlgHom hr
  let b := k.ofConv.comp e.symm.toAlgHom
  have he : b.comp (r).toAlgHom = k.ofConv :=
    AlgHom.ext fun x ↦ congrArg k.ofConv (e.symm_apply_apply x)
  change (ev) (atPoint k.ofConv (S).coaction (v - w)) = 0
  rw [← he,← N.parameterEvaluation_atPoint hb ν Z hν,map_sub,hv,sub_self,map_zero]

include hν h in
theorem same_compact (hr : Function.Bijective (r))
    (hs : Function.Surjective N.parabolicData.projection) (hZ : Z.IsIrreducible) :
    (S).IsIrreducible := by
  apply irreducible_of_joint (P := P) (MonoidHom.id (WithConv (A →ₐ[ℂ] ℂ)))
    (fun a b hab ↦ hP.separates a b (fun p ↦ hab (WithConv.toConv p)))
  have h₀ := joint_of_irreducible (P := M) (MonoidHom.id (WithConv (B →ₐ[ℂ] ℂ)))
    (fun a b hab ↦ hM.separates a b (fun p ↦ hab (WithConv.toConv p))) Z hZ
  apply h₀.of_bijective (ev) (same_compact_bijective N hb ν Z hν h hr)
  · intro k
    exact ⟨WithConv.toConv (k.ofConv.comp (r).toAlgHom),N.parameterEvaluation_atPoint hb ν Z hν _⟩
  intro X
  obtain ⟨Y,rfl⟩ := hs X
  exact ⟨Y.val,_,N.parameterEvaluation_action hb ν Z Y⟩

#print axioms same_compact
end ParityTensor
end ClassicalFPP.SectionSeven
