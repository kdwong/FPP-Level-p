import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalPoints
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-! Rational action of a single factor on a finite tensor product. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule

variable {I B : Type*} [Fintype I] [DecidableEq I]
  [CommRing B] [Bialgebra ℂ B] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- A rational action on one tensor factor, with trivial action on all
complementary factors. -/
@[instance_reducible] def piTensorFactorComodule (i : I) (d : TauCeti.Comodule ℂ B (V i)) :
    TauCeti.Comodule ℂ B (⨂[ℂ] j, V j) :=
  letI : TauCeti.Comodule ℂ B (⨂[ℂ] j : ({i}ᶜ : Set I), V j) := TauCeti.Comodule.trivial
  letI := d
  transport (tensor ℂ B (⨂[ℂ] j : ({i}ᶜ : Set I), V j) (V i))
    (PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i)

/-- The action of an algebraic point changes precisely the prescribed
tensor factor. -/
theorem piTensorFactorComodule_atPoint_tprod (i : I) (d : TauCeti.Comodule ℂ B (V i))
    (p : B →ₐ[ℂ] ℂ) (v : ∀ j, V j) :
    atPoint p (piTensorFactorComodule i d) (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v i (atPoint p d (v i))) := by
  let W := ⨂[ℂ] j : ({i}ᶜ : Set I), V j
  letI : TauCeti.Comodule ℂ B W := TauCeti.Comodule.trivial
  letI := d
  let c := tensor ℂ B W (V i)
  let e := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i
  letI := piTensorFactorComodule i d
  have hn := atPoint_natural p e.toLinearMap (transportHom c e).map_coact
    (PiTensorProduct.tprod ℂ v)
  have ht (w : W) : atPoint p (TauCeti.Comodule.trivial (R := ℂ) (C := B) (M := W)) w = w := by
    change LinearMap.tensorComponent p.toLinearMap (w ⊗ₜ[ℂ] (1 : B)) = w
    simp
  have hr : (fun j : ({i}ᶜ : Set I) ↦ Function.update v i (atPoint p d (v i)) j) =
      (fun j : ({i}ᶜ : Set I) ↦ v j) := by
    funext j
    exact Function.update_of_ne (fun h ↦ j.property (Set.mem_singleton_iff.mpr h)) _ _
  have he (u : ∀ j, V j) : e.toLinearMap (PiTensorProduct.tprod ℂ u) =
      PiTensorProduct.tprod ℂ (fun j : ({i}ᶜ : Set I) ↦ u j) ⊗ₜ[ℂ] u i :=
    PiTensorProduct.equivPiTensorComplSingletonTensor_tprod ℂ V i u
  apply e.injective
  change e.toLinearMap (atPoint p (transport c e) (PiTensorProduct.tprod ℂ v)) = _
  rw [← hn]
  change atPoint p c (e.toLinearMap (PiTensorProduct.tprod ℂ v)) =
    e.toLinearMap (PiTensorProduct.tprod ℂ (Function.update v i (atPoint p d (v i))))
  rw [he, he, hr, Function.update_self]
  change atPoint p (tensor ℂ B W (V i)) _ = _
  rw [atPoint_tensor, ht]

/-- The differentiated action changes precisely the prescribed tensor
factor and acts trivially on the complementary factors. -/
theorem piTensorFactorComodule_differential_tprod (i : I) (d : TauCeti.Comodule ℂ B (V i))
    (D : AlgebraicGroupLieAlgebra ℂ B) (v : ∀ j, V j) :
    letI := d
    let T := coactComponent (M := V i) (tangentFunctional B D)
    letI := piTensorFactorComodule i d
    coactComponent (tangentFunctional B D) (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v i (T (v i))) := by
  let W := ⨂[ℂ] j : ({i}ᶜ : Set I), V j
  letI : TauCeti.Comodule ℂ B W := TauCeti.Comodule.trivial
  letI := d
  let T := coactComponent (M := V i) (tangentFunctional B D)
  let c := tensor ℂ B W (V i)
  let e := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i
  letI := piTensorFactorComodule i d
  let f := transportHom c e
  have hn := differential_natural D f (PiTensorProduct.tprod ℂ v)
  have ht (w : W) : coactComponent (tangentFunctional B D) w = 0 := by
    change LinearMap.tensorComponent (tangentFunctional B D) (w ⊗ₜ[ℂ] (1 : B)) = 0
    have hz : tangentFunctional B D (1 : B) = 0 := by
      change Coalgebra.counit (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    rw [LinearMap.tensorComponent_tmul, hz, zero_smul]
  have hr : (fun j : ({i}ᶜ : Set I) ↦ Function.update v i (T (v i)) j) =
      (fun j : ({i}ᶜ : Set I) ↦ v j) := by
    funext j
    exact Function.update_of_ne (fun h ↦ j.property (Set.mem_singleton_iff.mpr h)) _ _
  have he (u : ∀ j, V j) : e.toLinearMap (PiTensorProduct.tprod ℂ u) =
      PiTensorProduct.tprod ℂ (fun j : ({i}ᶜ : Set I) ↦ u j) ⊗ₜ[ℂ] u i :=
    PiTensorProduct.equivPiTensorComplSingletonTensor_tprod ℂ V i u
  apply e.injective
  change f (coactComponent (tangentFunctional B D) (PiTensorProduct.tprod ℂ v)) = _
  rw [← hn]
  change coactComponent (tangentFunctional B D) (e.toLinearMap (PiTensorProduct.tprod ℂ v)) =
    e.toLinearMap (PiTensorProduct.tprod ℂ (Function.update v i (T (v i))))
  rw [he, he, hr, Function.update_self]
  rw [differential_tensor, ht, TensorProduct.zero_tmul, zero_add]

end ClassicalFPP.RationalComodule
