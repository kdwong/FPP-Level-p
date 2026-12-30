import SharedGK.Modules.Structure
import ClassicalFPP.ConnectedBilinearMap

/-! Multiplication on a matrix Lie algebra with connected compact action. -/
noncomputable section
open scoped TensorProduct
open TauCeti.Comodule
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B l : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates B l} (R : P.Presentation)
    [FiniteDimensional ℂ l]

/-- A bilinear operation on the Lie algebra with respect to which the
compact infinitesimal adjoint operators are derivations is equivariant for
the connected compact group. -/
theorem adjoint_bilinear_of_connected
    (hconn : ∀ b : B, b * b = b → b = 0 ∨ b = 1)
    (m : l →ₗ[ℂ] l →ₗ[ℂ] l)
    (hd : ∀ Z ∈ P.inclusion.range, ∀ x y,
      m ⁅Z,x⁆ y + m x ⁅Z,y⁆ = ⁅Z,m x y⁆)
    (k : R.K) (x y : l) :
    R.pair.adjoint k (m x y) = m (R.pair.adjoint k x) (R.pair.adjoint k y) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := P.adjoint
  rw [← R.adjoint_action,R.action_apply,R.action_apply,R.action_apply]
  symm
  apply bilinear_equivariant_of_connected R.separates hconn
  intro D x y
  have h (v : l) : LinearMap.tensorComponent (tangentFunctional B D) (P.adjoint.coact v) =
      ⁅P.inclusion D,v⁆ := R.adjoint_differential D v
  rw [h,h,h]
  exact hd _ ⟨D,rfl⟩ _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- If the compact group is connected, its adjoint action on the full
matrix Lie algebra respects ordinary matrix multiplication. -/
theorem adjoint_product_of_connected
    (hconn : ∀ b : B, b * b = b → b = 0 ∨ b = 1) (L : l ≃ₗ⁅ℂ⁆ (Mat))
    (k : R.K) (X Y : Mat) :
    L (R.pair.adjoint k (L.symm (X * Y))) =
      L (R.pair.adjoint k (L.symm X)) * L (R.pair.adjoint k (L.symm Y)) := by
  let m : l →ₗ[ℂ] l →ₗ[ℂ] l :=
    LinearMap.mk₂ ℂ (fun x y ↦ L.symm (L x * L y))
      (by intros; rw [map_add,add_mul,map_add])
      (by intros; rw [map_smul,smul_mul_assoc,map_smul])
      (by intros; rw [map_add,mul_add,map_add])
      (by intros; rw [map_smul,mul_smul_comm,map_smul])
  have hLi : Function.Injective L := L.injective
  have hm (x y : l) : L (m x y) = L x * L y := L.apply_symm_apply _
  have hd (Z : l) (_ : Z ∈ P.inclusion.range) (x y : l) :
      m ⁅Z,x⁆ y + m x ⁅Z,y⁆ = ⁅Z,m x y⁆ := by
    apply hLi
    rw [map_add,hm,hm,L.map_lie,L.map_lie,L.map_lie,hm]
    simp only [Ring.lie_def]
    noncomm_ring
  have h : m (L.symm X) (L.symm Y) = L.symm (X * Y) := by
    apply hLi
    rw [hm,L.apply_symm_apply,L.apply_symm_apply,L.apply_symm_apply]
  rw [← h,adjoint_bilinear_of_connected R hconn m hd,hm]

end ClassicalFPP.ABPTV
