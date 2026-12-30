import AlgebraicFPP.Symplectic.ProductCompactAssembly
import AlgebraicFPP.Symplectic.PieriTangent

/-! The two rational tangent modules of a unitary group, including empty blocks. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ


variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
    (C : UnitaryCompactCoordinates A₀ p q)


open Matrix
open private rankMap rankMap_action from AlgebraicFPP.Symplectic.PieriTangent

private theorem transport_point {U W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (d : RationalRepresentation A₀ U) (e : W ≃ₗ[ℂ] U)
    (k : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) (v : W) :
    e (atPoint k (RationalComodule.transport d e) v) = atPoint k d (e v) := by
  letI := d
  letI := RationalComodule.transport d e
  exact (atPoint_natural k e.toLinearMap (transportHom d e).map_coact v).symm

private def plusMap (p q : ℕ) :
    (V[p] ⊗[ℂ] Module.Dual ℂ V[q]) ≃ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ :=
  (TensorProduct.comm ℂ _ _).trans (rankMap q p)

private def ePlus (p q : ℕ) :
    (Fin (p*q) → ℂ) ≃ₗ[ℂ] (V[p] ⊗[ℂ] Module.Dual ℂ V[q]) :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_matrix])).trans (plusMap p q).symm

private def eMinus (p q : ℕ) :
    (Fin (p*q) → ℂ) ≃ₗ[ℂ] (Module.Dual ℂ V[p] ⊗[ℂ] V[q]) :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_matrix,Nat.mul_comm])).trans
    (rankMap p q).symm

def plusCoordinates (p q : ℕ) :
    (Fin (p*q) → ℂ) ≃ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ :=
  (ePlus p q).trans (plusMap p q)

def minusCoordinates (p q : ℕ) :
    (Fin (p*q) → ℂ) ≃ₗ[ℂ] Matrix (Fin q) (Fin p) ℂ :=
  (eMinus p q).trans (rankMap p q)

def tangents : UnitaryDirection → RationalRepresentation A₀ (Fin (p*q) → ℂ)
  | .plus => RationalComodule.transport
      (fromProduct C (centralNativeCompactDefining p) (dualDefining q)) (ePlus p q)
  | .minus => RationalComodule.transport
      (fromProduct C (dualDefining p) (centralNativeCompactDefining q)) (eMinus p q)

theorem plusCoordinates_act (k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (x : Fin (p*q) → ℂ) :
    plusCoordinates p q (atPoint k.ofConv (tangents C .plus) x) =
      ((C.points k).1).val * plusCoordinates p q x * ((C.points k).2⁻¹).val := by
  obtain ⟨⟨g,h⟩,rfl⟩ := C.points.symm.surjective k
  simp only [plusCoordinates,LinearEquiv.trans_apply,tangents,transport_point,
    C.points.apply_symm_apply]
  generalize ePlus p q x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u f =>
    rw [fromProduct_act]
    exact (rankMap_action h g f u).symm
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv,Matrix.mul_add,Matrix.add_mul]

theorem minusCoordinates_act (k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (x : Fin (p*q) → ℂ) :
    minusCoordinates p q (atPoint k.ofConv (tangents C .minus) x) =
      ((C.points k).2).val * minusCoordinates p q x * ((C.points k).1⁻¹).val := by
  obtain ⟨⟨g,h⟩,rfl⟩ := C.points.symm.surjective k
  simp only [minusCoordinates,LinearEquiv.trans_apply,tangents,transport_point,
    C.points.apply_symm_apply]
  generalize eMinus p q x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    rw [fromProduct_act]
    exact (rankMap_action g h f u).symm
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv,Matrix.mul_add,Matrix.add_mul]

end ClassicalFPP.UnitaryPieri
