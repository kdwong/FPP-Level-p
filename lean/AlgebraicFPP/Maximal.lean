import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.MaximalSubmodule

/-! Existence of a maximal proper submodule for a finitely generated
algebraic $(\mathfrak g,K)$-module. -/

open Langlands.RealCoveringGroups Langlands.HarishChandra Representation

namespace ClassicalFPP.ABPTV

/-- A nonzero module finitely generated over the enveloping algebra
has a maximal proper simultaneous submodule. -/
theorem maximal_subrepresentation {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {P : HarishChandraPair K g} (X : GK.{0} P) [Nontrivial X.V]
    (h : IsFinitelyGeneratedLieAction X.lieAction) :
    ∃ N : Subrepresentation X.obj.ρ, IsCoatom N := by
  haveI := P.finite
  have hn := joint_coatom X.compactAction h
  rw [show joint X.compactAction X.lieAction = X.obj.ρ from X.joint_eq] at hn
  exact hn

end ClassicalFPP.ABPTV
