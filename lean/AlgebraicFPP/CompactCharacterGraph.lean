import AlgebraicFPP.AdjointSplitting

/-! An invariant graph between a cyclic module and a simple module. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open UniversalEnvelopingAlgebra RationalComodule
namespace CompactCharacter
variable {l : Type} [LieRing l] [LieAlgebra ℂ l] {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
variable {W : Type} [AddCommGroup W] [Module ℂ W] (τ : l →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- The diagonal action on the direct sum of two modules. -/
def diagonal : l →ₗ⁅ℂ⁆ Module.End ℂ (V × W) where
  toFun X := LinearMap.prodMap (σ X) (τ X)
  map_add' X Y := by
    rw [map_add,map_add]
    rfl
  map_smul' c X := by
    rw [map_smul,map_smul,RingHom.id_apply]
    rfl
  map_lie' {X Y} := by
    rw [σ.map_lie,τ.map_lie]
    rfl

/-- A proper invariant relation between a cyclic module and a simple
module, containing the two chosen generators as a pair, is the graph
of an intertwining map. -/
theorem graph (v : V) (w : W)
    (hgen : ∀ T : Submodule ℂ V, (∀ X u, u ∈ T → σ X u ∈ T) → v ∈ T → T = ⊤)
    (hs : ∀ T : Submodule ℂ W, (∀ X u, u ∈ T → τ X u ∈ T) → T = ⊥ ∨ T = ⊤)
    (N : Submodule ℂ (V × W)) (hn : (v,w) ∈ N)
    (hi : ∀ X u, u ∈ N → diagonal σ τ X u ∈ N) (hp : (0,w) ∉ N) :
    ∃ f : V →ₗ[ℂ] W, f v = w ∧ ∀ X u, f (σ X u) = τ X (f u) := by
  let K := N.comap (LinearMap.inr ℂ V W)
  have hk : K = ⊥ := by
    have hK (X : l) (y : W) (hy : y ∈ K) : τ X y ∈ K := by
      have h : (σ X 0,τ X y) ∈ N := hi X (0,y) hy
      rwa [map_zero] at h
    apply (hs K hK).resolve_right
    intro he
    apply hp
    change w ∈ K
    rw [he]
    trivial
  let p := (LinearMap.fst ℂ V W).comp N.subtype
  have hinj : Function.Injective p := by
    apply (injective_iff_map_eq_zero p).mpr
    rintro ⟨⟨x,y⟩,hxy⟩ h
    change x = 0 at h
    subst x
    have hy : y ∈ K := hxy
    rw [hk,Submodule.mem_bot] at hy
    subst y
    rfl
  have hon : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    refine hgen p.range ?_ ⟨⟨(v,w),hn⟩,rfl⟩
    rintro X _ ⟨u,rfl⟩
    exact ⟨⟨_,hi X u.val u.property⟩,rfl⟩
  let e := LinearEquiv.ofBijective p ⟨hinj,hon⟩
  let f := (LinearMap.snd ℂ V W).comp (N.subtype.comp e.symm.toLinearMap)
  have hf (x : V) (y : W) (h : (x,y) ∈ N) : f x = y := by
    let z : N := ⟨(x,y),h⟩
    change (e.symm (e z)).val.2 = y
    rw [e.symm_apply_apply]
  refine ⟨f,hf v w hn,?_⟩
  intro X x
  have hm : (x,f x) ∈ N := by
    have he : (e.symm x).val.1 = x := e.apply_symm_apply x
    rw [← show (e.symm x).val = (x,f x) from Prod.ext he rfl]
    exact (e.symm x).property
  exact hf _ _ (hi X _ hm)

end CompactCharacter
end ABPTV

end ClassicalFPP
