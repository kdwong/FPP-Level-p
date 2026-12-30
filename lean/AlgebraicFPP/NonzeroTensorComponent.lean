import SharedGK.RationalRepresentations.SeparatingPoints
import SharedGK.Modules.Basic

/-! Projection of a prescribed nonzero linear map to a tensor factor with the same infinitesimal translation. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {U V W Z : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

theorem nonzero_first_component {ι : Type} (A : ι → Module.End ℂ U)
    (D : ι → Module.End ℂ V) (L : ι → Module.End ℂ Z) (η : ι → ℂ)
    (E : V ⊗[ℂ] W →ₗ[ℂ] Z) (hE : Function.Bijective E)
    (he : ∀ i v w, E (D i v ⊗ₜ[ℂ] w) = L i (E (v ⊗ₜ[ℂ] w)))
    (T : U →ₗ[ℂ] Z) (ht : T ≠ 0)
    (h : ∀ i u, T (A i u) + η i • T u = L i (T u)) :
    ∃ f : U →ₗ[ℂ] V, f ≠ 0 ∧ ∀ i u, f (A i u) + η i • f u = D i (f u) := by
  let F := LinearEquiv.ofBijective E hE
  have ha (i : ι) (z : Z) : F.symm (L i z) = (D i).rTensor W (F.symm z) := by
    obtain ⟨x,rfl⟩ := F.surjective z
    rw [F.symm_apply_apply]
    apply F.symm_apply_eq.mpr
    change L i (E x) = E ((D i).rTensor W x)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul v w => rw [LinearMap.rTensor_tmul,he]
  obtain ⟨u,hu⟩ : ∃ u, T u ≠ 0 := by
    by_contra! h'
    exact ht (LinearMap.ext h')
  let b := Module.Free.chooseBasis ℂ W
  obtain ⟨j,hj⟩ : ∃ j, LinearMap.tensorComponent (b.coord j) (F.symm (T u)) ≠ 0 := by
    by_contra! hn
    apply hu
    apply F.symm.injective
    rw [map_zero]
    apply tensor_eq_of_separating_functionals b.coord
      (fun _ _ h' ↦ b.repr.injective (Finsupp.ext h'))
    intro j
    rw [hn j,map_zero]
  let a : Z →ₗ[ℂ] V := (LinearMap.tensorComponent (b.coord j)).comp F.symm.toLinearMap
  refine ⟨a.comp T,fun e ↦ hj (LinearMap.congr_fun e u),?_⟩
  intro i v
  change a (T (A i v)) + η i • a (T v) = D i (a (T v))
  rw [← map_smul,← map_add,h]
  change LinearMap.tensorComponent (b.coord j) (F.symm (L i (T v))) = _
  rw [ha,LinearMap.rTensor_def,LinearMap.tensorComponent_map,LinearMap.comp_id]
  rfl

end ClassicalFPP.CompactFactor
