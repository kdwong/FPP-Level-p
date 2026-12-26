import ClassicalFPP.CoordinateConjugation
import Mathlib.RingTheory.Bialgebra.Equiv

noncomputable section

set_option autoImplicit false

open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.CoordinateConjugation

variable {B C : Type*} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  (e : B ≃ₐc[ℂ] C) (γ : CoordinateConjugation B)

private def transportEquiv : C ≃ₛₗ[starRingEnd ℂ] C :=
  e.symm.toAlgEquiv.toLinearEquiv.trans (γ.equiv.trans e.toAlgEquiv.toLinearEquiv)

private theorem transportEquiv_apply (x : C) :
    transportEquiv e γ x = e (γ.equiv (e.symm x)) := rfl

private theorem tensor_transport (t : B ⊗[ℂ] B) :
    TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap
        (TensorProduct.congr γ.equiv γ.equiv t) =
      TensorProduct.congr (transportEquiv e γ) (transportEquiv e γ)
        (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul]
    change e (γ.equiv x) ⊗ₜ[ℂ] e (γ.equiv y) =
      e (γ.equiv (e.symm (e x))) ⊗ₜ[ℂ] e (γ.equiv (e.symm (e y)))
    rw [e.symm_apply_apply, e.symm_apply_apply]

/-- Transport the actual real coordinate structure along an isomorphism of algebraic groups. -/
def transport : CoordinateConjugation C where
  equiv := transportEquiv e γ
  involutive x := by
    change e (γ.equiv (e.symm (e (γ.equiv (e.symm x))))) = x
    rw [e.symm_apply_apply, γ.involutive, e.apply_symm_apply]
  map_one := by
    change e (γ.equiv (e.symm 1)) = 1
    rw [_root_.map_one e.symm, γ.map_one, _root_.map_one e]
  map_mul x y := by
    change e (γ.equiv (e.symm (x * y))) = e (γ.equiv (e.symm x)) * e (γ.equiv (e.symm y))
    rw [_root_.map_mul e.symm, γ.map_mul, _root_.map_mul e]
  counit x :=
    (CoalgHomClass.counit_comp_apply e.toBialgHom _).trans
      ((γ.counit _).trans (congrArg conj (CoalgHomClass.counit_comp_apply e.symm.toBialgHom x)))
  comul x := by
    have he : TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap
        (Coalgebra.comul (R := ℂ) (e.symm x)) = Coalgebra.comul (R := ℂ) x :=
      (CoalgHomClass.map_comp_comul_apply e.toBialgHom _).trans
        (congrArg (Coalgebra.comul (R := ℂ)) (e.apply_symm_apply x))
    exact (CoalgHomClass.map_comp_comul_apply e.toBialgHom _).symm.trans
      ((congrArg (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap)
        (γ.comul (e.symm x))).trans
        ((tensor_transport e γ _).trans
          (congrArg (TensorProduct.congr (transportEquiv e γ) (transportEquiv e γ)) he)))

theorem transport_apply (x : C) : (transport e γ).equiv x = e (γ.equiv (e.symm x)) := rfl

theorem transport_intertwines (x : B) :
    e (γ.equiv x) = (transport e γ).equiv (e x) :=
  (congrArg (fun b ↦ e (γ.equiv b)) (e.symm_apply_apply x)).symm

end ClassicalFPP.CoordinateConjugation
