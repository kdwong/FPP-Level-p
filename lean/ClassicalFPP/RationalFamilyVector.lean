import SharedGK.Modules.Basic
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section
open scoped TensorProduct
open TauCeti.Comodule WithConv
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.RationalComodule

variable {B V ι : Type} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
  (c : TauCeti.Comodule ℂ B V) (v : ι → V)

/-- A tuple of vectors regarded as a tensor with a trivial second factor. -/
def familyTensor (v : ι → V) : V ⊗[ℂ] (ι → ℂ) :=
  ∑ j, v j ⊗ₜ[ℂ] Pi.single j 1

theorem familyTensor_component (j : ι) :
    LinearMap.tensorComponent (LinearMap.proj j : (ι → ℂ) →ₗ[ℂ] ℂ) (familyTensor v) =
      v j := by
  simp [familyTensor, LinearMap.tensorComponent_tmul, Pi.single_apply]

theorem familyTensor_injective : Function.Injective (familyTensor (ι := ι) (V := V)) := by
  intro v w h
  funext j
  rw [← familyTensor_component v j, ← familyTensor_component w j, h]

/-- The diagonal action on a finite family of vectors. -/
def familyCoaction (ι : Type) : TauCeti.Comodule ℂ B (V ⊗[ℂ] (ι → ℂ)) :=
  letI := c
  letI : TauCeti.Comodule ℂ B (ι → ℂ) := trivial
  tensor ℂ B V (ι → ℂ)

theorem atPoint_familyTensor (p : B →ₐ[ℂ] ℂ) :
    atPoint p (familyCoaction c ι) (familyTensor v) =
      familyTensor (fun j ↦ atPoint p c (v j)) := by
  let d : TauCeti.Comodule ℂ B (ι → ℂ) := trivial
  have hd (w : ι → ℂ) : atPoint p d w = w := by
    change LinearMap.tensorComponent p.toLinearMap (w ⊗ₜ[ℂ] (1 : B)) = w
    rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  unfold familyTensor
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (atPoint_tensor p c d (v j) (Pi.single j 1)).trans
    (congrArg (fun u ↦ atPoint p c (v j) ⊗ₜ[ℂ] u) (hd _))

theorem fixed_familyTensor_iff (p : B →ₐ[ℂ] ℂ) :
    atPoint p (familyCoaction c ι) (familyTensor v) = familyTensor v ↔
      ∀ j, atPoint p c (v j) = v j := by
  rw [atPoint_familyTensor, familyTensor_injective.eq_iff, funext_iff]

private theorem differential_tensor_zero {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ B W) (D : AlgebraicGroupLieAlgebra ℂ B) (x : V) (w : W)
    (hx : LinearMap.tensorComponent (tangentFunctional B D) (c.coact x) = 0)
    (hw : LinearMap.tensorComponent (tangentFunctional B D) (d.coact w) = 0) :
    letI := c
    letI := d
    LinearMap.tensorComponent (tangentFunctional B D)
      ((tensor ℂ B V W).coact (x ⊗ₜ[ℂ] w)) = 0 := by
  let _ := c
  let _ := d
  have he := differential_tensor D x w
  simp only [coactComponent_apply] at he
  rw [hx,hw,TensorProduct.tmul_zero,TensorProduct.zero_tmul,add_zero] at he
  exact he

private theorem trivial_tangent_zero {W : Type} [AddCommGroup W] [Module ℂ W]
    (D : AlgebraicGroupLieAlgebra ℂ B) (w : W) :
    LinearMap.tensorComponent (tangentFunctional B D)
      ((trivial : TauCeti.Comodule ℂ B W).coact w) = 0 := by
  change LinearMap.tensorComponent (tangentFunctional B D) (w ⊗ₜ[ℂ] (1 : B)) = 0
  have h₁ : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  rw [LinearMap.tensorComponent_tmul,h₁,zero_smul]

theorem differential_familyTensor (D : AlgebraicGroupLieAlgebra ℂ B)
    (h : ∀ j, LinearMap.tensorComponent (tangentFunctional B D) (c.coact (v j)) = 0) :
    LinearMap.tensorComponent (tangentFunctional B D)
      ((familyCoaction c ι).coact (familyTensor v)) = 0 := by
  unfold familyTensor
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact differential_tensor_zero c (trivial : TauCeti.Comodule ℂ B (ι → ℂ)) D
    (v j) (Pi.single j 1) (h j) (trivial_tangent_zero D _)

end ClassicalFPP.RationalComodule
