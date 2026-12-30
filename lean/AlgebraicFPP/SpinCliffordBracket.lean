import AlgebraicFPP.SpinCliffordGenerator

/-! The Clifford formula respects Lie brackets, with no scalar error.
The same formula restricts to either half-spin space. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
variable {X Y : Matrix (Fin n) (Fin n) ℂ}

theorem matrixGenerator_rotation (hx : X.transpose = -X) (i j : Fin n) :
    ⁅matrixGenerator F X,rotation F i j⁆ =
      (∑ k, X k i • rotation F k j) + ∑ k, X k j • rotation F i k := by
  let M := matrixGenerator F X
  have h (a b : End ℂ V) : ⁅M,a*b⁆ = ⁅M,a⁆ * b + a * ⁅M,b⁆ := by
    simp only [Ring.lie_def,sub_mul,mul_sub,mul_assoc]
    abel
  rw [SpinClifford.rotation,lie_smul,h,matrixGenerator_coordinate F hx,matrixGenerator_coordinate F hx]
  simp only [Finset.sum_mul,Finset.mul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    smul_add,Finset.smul_sum,SpinClifford.rotation]
  congr 1 <;> exact Finset.sum_congr rfl (fun _ _ ↦ smul_comm _ _ _)

private theorem sum_rotation_first :
    (∑ i, ∑ j, Y i j • ∑ k, X k i • rotation F k j) =
      ∑ k, ∑ j, (X*Y) k j • rotation F k j := by
  simp only [Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

private theorem sum_rotation_second :
    (∑ i, ∑ j, Y i j • ∑ k, X k j • rotation F i k) =
      ∑ i, ∑ k, (Y*X.transpose) i k • rotation F i k := by
  simp only [Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul,Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem matrixGenerator_lie (hx : X.transpose = -X) (Y : Matrix (Fin n) (Fin n) ℂ) :
    matrixGenerator F ⁅X,Y⁆ = ⁅matrixGenerator F X,matrixGenerator F Y⁆ := by
  have h : ⁅X,Y⁆ = X*Y + Y*X.transpose := by rw [Ring.lie_def,hx,mul_neg,sub_eq_add_neg]
  rw [h,map_add]
  change _ = ⁅matrixGenerator F X, (1/2 : ℂ) • ∑ i, ∑ j, Y i j • rotation F i j⁆
  simp only [lie_smul, lie_sum, matrixGenerator_rotation F hx, smul_add,
    Finset.sum_add_distrib,sum_rotation_first,sum_rotation_second]
  rfl

variable (ε : ℂ)

theorem matrixGenerator_preserves (X : Matrix (Fin n) (Fin n) ℂ) (x : spinRow F ε) :
    matrixGenerator F X x.val ∈ spinRow F ε := by
  change ((1/2 : ℂ) • ∑ i, ∑ j, X i j • rotation F i j : End ℂ V) x.val ∈ _
  simp only [LinearMap.smul_apply,LinearMap.sum_apply]
  exact (spinRow F ε).smul_mem _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ (spinRow F ε).smul_mem _ (rowGenerator F ε i j x).property)

def rowMatrixGenerator : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] End ℂ (spinRow F ε) where
  toFun X := ((matrixGenerator F X).comp (spinRow F ε).subtype).codRestrict _
    (matrixGenerator_preserves F ε X)
  map_add' X Y := LinearMap.ext fun x ↦ Subtype.ext (by
    change matrixGenerator F (X+Y) x.val = matrixGenerator F X x.val + matrixGenerator F Y x.val
    rw [map_add,LinearMap.add_apply])
  map_smul' z X := LinearMap.ext fun x ↦ Subtype.ext (by
    change matrixGenerator F (z • X) x.val = z • matrixGenerator F X x.val
    rw [map_smul,LinearMap.smul_apply])

theorem rowMatrixGenerator_lie (hx : X.transpose = -X) (Y : Matrix (Fin n) (Fin n) ℂ) :
    rowMatrixGenerator F ε ⁅X,Y⁆ = ⁅rowMatrixGenerator F ε X,rowMatrixGenerator F ε Y⁆ := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change matrixGenerator F ⁅X,Y⁆ x.val = ⁅matrixGenerator F X,matrixGenerator F Y⁆ x.val
  rw [matrixGenerator_lie F hx]

theorem rowMatrixGenerator_plane {i j : Fin n} (h : i ≠ j) :
    rowMatrixGenerator F ε (skewUnit i j) = rowGenerator F ε i j :=
  LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (matrixGenerator_skewUnit F h) x.val)

end ClassicalFPP.SectionSeven.Axes
