import SharedGK.Modules.Basic
import AlgebraicFPP.SpinTorusAxes
import AlgebraicFPP.PlaneSignedTorus

/-! Uniqueness of a homomorphism from a split torus given its differential. -/


set_option Elab.async false
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]


theorem torus_map_ext (f g : A →ₐc[ℂ] DiagonalLaurentCoordinate I)
    (h : ∀ i, coordinateTangentMap f (diagonalLaurentTangent i) =
      coordinateTangentMap g (diagonalLaurentTangent i)) : f = g := by
  let c : TauCeti.Comodule ℂ A A := inferInstance
  let d (t : A →ₐc[ℂ] DiagonalLaurentCoordinate I) :=
    corestrictRationalComodule t.toCoalgHom c
  suffices e : f.toLinearMap - g.toLinearMap = 0 by
    ext x : 1
    exact DFunLike.congr_fun (sub_eq_zero.mp e) x
  by_contra hn
  obtain ⟨β,x,hx,he⟩ := diagonalLaurent_detects_weight (d f) _ hn
  have hi (i : I) :=
    congrArg (tangentFunctional A) (h i)
  have he' : (d g).coact x = (d f).coact x := by
    rw [he]
    apply diagonalLaurent_coact_of_eigen
    intro i
    have hc : LinearMap.tensorComponent (diagonalLaurentExponent i) ((d g).coact x) =
        LinearMap.tensorComponent (diagonalLaurentExponent i) ((d f).coact x) := by
      specialize hi i
      rw [coordinateTangentMap_functional,coordinateTangentMap_functional,
        diagonalLaurentTangent_functional] at hi
      change LinearMap.tensorComponent _ (TensorProduct.map LinearMap.id g.toLinearMap (c.coact x)) =
        LinearMap.tensorComponent _ (TensorProduct.map LinearMap.id f.toLinearMap (c.coact x))
      rw [LinearMap.tensorComponent_map,LinearMap.tensorComponent_map]
      exact congrArg (fun l ↦ LinearMap.id (LinearMap.tensorComponent l (c.coact x))) hi.symm
    rw [hc,he,LinearMap.tensorComponent_tmul,diagonalLaurentExponent_monomial]
  let E := (TensorProduct.lid ℂ (DiagonalLaurentCoordinate I)).toLinearMap.comp
    ((Coalgebra.counit : A →ₗ[ℂ] ℂ).rTensor (DiagonalLaurentCoordinate I))
  have hd (t : A →ₐc[ℂ] DiagonalLaurentCoordinate I) : E ((d t).coact x) = t x := by
    have hm (w : A ⊗[ℂ] A) :
        E (TensorProduct.map LinearMap.id t.toLinearMap w) =
        t ((TensorProduct.lid ℂ A) ((Coalgebra.counit (R := ℂ)).rTensor _ w)) := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul x y => simp [E]; rfl
    exact (hm (Coalgebra.comul x)).trans (by rw [Coalgebra.rTensor_counit_comul,TensorProduct.lid_tmul,one_smul])
  apply hx
  rw [LinearMap.sub_apply,sub_eq_zero]
  exact (hd f).symm.trans (by rw [← he',hd]; rfl)

#print axioms torus_map_ext
end ClassicalFPP.SectionSix
