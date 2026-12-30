import AlgebraicFPP.Symplectic.DirectSummandSupport
import AlgebraicFPP.Symplectic.ConnectedSimpleQuotient
import ClassicalFPP.RationalConnectedIntertwiners
import SharedGK.Subquotients.Subobjects

/-! Recognition of a subquotient on one direct summand. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (M Y : Representations.{u} P) (hp : AlgebraicPointsSeparate B)
  (hc : ∀ x : B, x * x = x → x = 0 ∨ x = 1) (hi : Y.IsIrreducible)

include hp hc hi in
theorem subquotient_of_stable_map
    (T : Submodule ℂ M.V) (ht : ∀ x v, v ∈ T → M.action x v ∈ T)
    (f : T →ₗ[ℂ] Y.V) (hn : ∃ v, f v ≠ 0)
    (hf : ∀ x (v : T), f ⟨M.action x v,ht x v v.property⟩ = Y.action x (f v)) :
    IsSubquotient Y M := by
  letI := M.coaction
  letI := Y.coaction
  let D := lieStableSubcomoduleOfConnected hp hc T (fun X v hv ↦ by
    have he := LinearMap.congr_fun (M.differential X) v
    exact he ▸ ht (P.inclusion X) v hv)
  let S : M.StableSubmodule := ⟨D,ht⟩
  letI := S.asGK.coaction
  let q : S.asGK.V →ₗ[ℂ] Y.V := f
  have hL (x : g) (v : S.asGK.V) : q (S.asGK.action x v) = Y.action x (q v) :=
    hf x v
  have hn' : q ≠ 0 := by
    obtain ⟨v,hv⟩ := hn
    exact fun h ↦ hv (LinearMap.congr_fun h v)
  have hq : S.asGK.Intertwines Y q := by
    refine ⟨hL,Eq.symm (colinear_of_lieIntertwining_of_connected hp hc q ?_)⟩
    intro X v
    have he := hL (P.inclusion X) v
    rw [S.asGK.differential,Y.differential] at he
    exact he
  exact ⟨S.asGK,ofMap S.inclusion S.inclusion_intertwines,ofMap q hq,
    fun _ _ h ↦ Subtype.ext h,Y.lie_surjective_of_simple hp hc hi S.asGK.action q hn' hL⟩

include hp hc hi in
/-- An irreducible subquotient of an arbitrary direct sum of copies
of a representation of a connected pair is a subquotient of one copy. -/
theorem subquotient_of_components {U ι : Type*} [AddCommGroup U] [Module ℂ U]
    (d : g → Module.End ℂ U) (c : ι → U →ₗ[ℂ] M.V)
    (sep : ∀ u, (∀ i, c i u = 0) → u = 0)
    (fin : ∀ u, ∃ s : Finset ι, ∀ i ∉ s, c i u = 0)
    (h : ∀ i x u, c i (d x u) = M.action x (c i u))
    (q : U →ₗ[ℂ] Y.V) (hq : ∀ x u, q (d x u) = Y.action x (q u))
    (hn : ∃ u, q u ≠ 0) :
    IsSubquotient Y M := by
  obtain ⟨T,ht,f,hf,hL⟩ := one_component d M.action Y.action c sep fin h q hq hn
  exact M.subquotient_of_stable_map Y hp hc hi T ht f hf hL

end ClassicalFPP.Representations
