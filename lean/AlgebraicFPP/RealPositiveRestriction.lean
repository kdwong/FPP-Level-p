import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionPair
import AlgebraicFPP.RealPlaneQuotient

/-! Restriction to the positive determinant group with the positive
scalar subgroup acting trivially, as in §9.3. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 370000
set_option maxRecDepth 2550

namespace ClassicalFPP.ABPTV
variable {K J g l : Type} [Group K] [Group J]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : HarishChandraPair K g} {Q : HarishChandraPair J l}

attribute [local instance 100] LieRing.ofAssociativeRing
namespace ReflectionPair
variable (C : ReflectionPair P Q) (Y : GK.{0} Q)

/-- The Lie action restricted to the derived group. The projection
removes only directions acting trivially on the given module. -/
theorem action_of_trivial_kernel (hz : ∀ x, C.p x = 0 → Y.lieAction x = 0) :
    ∃ d : g →ₗ⁅ℂ⁆ Module.End ℂ Y.V, ∀ x, d (C.p x) = Y.lieAction x := by
  obtain ⟨s,hs⟩ := C.surjective.hasRightInverse
  let f (a : g) := Y.lieAction (s a)
  have hf (x : l) : f (C.p x) = Y.lieAction x := by
    have he := hz (s (C.p x) - x) (by rw [map_sub,hs,sub_self])
    rw [map_sub] at he
    exact sub_eq_zero.mp he
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_lie' := ?_ }, hf⟩
  · intro a b
    obtain ⟨x,rfl⟩ := C.surjective a
    obtain ⟨y,rfl⟩ := C.surjective b
    rw [← map_add,hf,hf,hf,map_add]
  · intro c a
    obtain ⟨x,rfl⟩ := C.surjective a
    change f (c • C.p x) = c • f (C.p x)
    rw [← map_smul,hf,hf,map_smul]
  · intro a b
    obtain ⟨x,rfl⟩ := C.surjective a
    obtain ⟨y,rfl⟩ := C.surjective b
    change f ⁅C.p x,C.p y⁆ = ⁅f (C.p x),f (C.p y)⁆
    rw [← C.p.map_lie,hf,hf,hf,Y.lieAction.map_lie]

/-- Rationality and the two compatibility laws on the subgroup of index two. -/
theorem compatible_restriction (d : g →ₗ⁅ℂ⁆ Module.End ℂ Y.V)
    (hd : ∀ x, d (C.p x) = Y.lieAction x) :
    IsGKModule P (Y.compactAction.comp C.i) d := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro v
    obtain ⟨U,hu,hf⟩ := Y.isGK.1.1 v
    let T : Subrepresentation (Y.compactAction.comp C.i) :=
      ⟨U.toSubmodule, fun k _ h ↦ U.apply_mem_toSubmodule (C.i k) h⟩
    exact ⟨T,hu,hf⟩
  · intro v f
    obtain ⟨b,hb⟩ := Y.isGK.1.2 v f
    exact ⟨C.coord b, fun k ↦ (C.point k b).trans (hb (C.i k))⟩
  · intro k a v
    obtain ⟨x,rfl⟩ := C.surjective a
    rw [← C.adj,hd,hd]
    exact Y.isGK.2.1 (C.i k) x v
  · intro D v f
    obtain ⟨b,hb,he⟩ := Y.isGK.2.2 (coordinateTangentMap C.coord D) v f
    refine ⟨C.coord b, fun k ↦ (C.point k b).trans (hb (C.i k)), ?_⟩
    rw [← C.tangent,hd,← he]
    exact (LinearMap.congr_fun (coordinateTangentMap_functional C.coord D) b).symm

/-- On restriction the vector space is unchanged, including when the
compact restriction has two inequivalent simple summands. -/
theorem exists_restriction (hz : ∀ x, C.p x = 0 → Y.lieAction x = 0) :
    ∃ (W : GK.{0} P) (a : Representation.IntertwiningMap W.compactAction
      (Y.compactAction.comp C.i)),
      Function.Bijective a ∧ ∀ x v, a (W.lieAction (C.p x) v) = Y.lieAction x (a v) := by
  obtain ⟨d,hd⟩ := C.action_of_trivial_kernel Y hz
  let W : GK.{0} P := ofActions (C.compatible_restriction Y d hd)
  let a : Representation.IntertwiningMap W.compactAction (Y.compactAction.comp C.i) :=
    ⟨LinearMap.id, fun _ ↦ rfl⟩
  exact ⟨W,a,Function.bijective_id,fun x v ↦ LinearMap.congr_fun (hd x) v⟩

#print axioms exists_restriction
end ReflectionPair
end ClassicalFPP.ABPTV
