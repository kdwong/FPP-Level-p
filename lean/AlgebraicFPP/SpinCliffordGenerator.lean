import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRealFrame
import AlgebraicFPP.SpinRowDerivative

/-! The infinitesimal spin action of a skew matrix, normalized to act by
$-e_i e_j/2$ on the elementary oriented plane. -/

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

theorem rotation_on_coordinate (i j k : Fin n) :
    ⁅rotation F i j,coordinate F k⁆ =
      (if j = k then coordinate F i else 0) -
        (if i = k then coordinate F j else 0) := by
  rw [Ring.lie_def]
  by_cases he : i = j
  · subst j
    rw [SpinClifford.rotation,coordinate_square,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
      neg_mul,one_mul,mul_neg,mul_one,sub_self,sub_self]
  by_cases hj : j = k
  · subst k
    simp only [if_true,if_pos rfl,if_neg he,sub_zero,rotation_commutator_right F he]
  by_cases hi : i = k
  · subst k
    simp only [if_true,if_pos rfl,if_neg hj,zero_sub,rotation_commutator_left F he]
  rw [if_neg hj,if_neg hi,sub_self,SpinClifford.rotation,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    mul_assoc, coordinate_anticommute F hj, mul_neg, ← mul_assoc,
    coordinate_anticommute F hi, neg_mul, neg_neg, mul_assoc,sub_self]

def matrixGenerator : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] End ℂ V where
  toFun X := (1/2 : ℂ) • ∑ i, ∑ j, X i j • rotation F i j
  map_add' := by
    intros
    simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib,smul_add]
  map_smul' := by
    intro t X
    simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,← Finset.smul_sum]
    exact smul_comm _ _ _

theorem matrixGenerator_single (i j : Fin n) :
    matrixGenerator F (single i j 1) = (1/2 : ℂ) • rotation F i j := by
  change (1/2 : ℂ) • ∑ s, ∑ t, single i j (1 : ℂ) s t • rotation F s t = _
  simp [Matrix.single_apply,ite_and,ite_smul]

theorem rotation_skew {i j : Fin n} (h : i ≠ j) :
    rotation F j i = -rotation F i j := by
  rw [SpinClifford.rotation,SpinClifford.rotation,coordinate_anticommute F (Ne.symm h),smul_neg]

theorem half_double {W : Type} [AddCommGroup W] [Module ℂ W] (x : W) :
    (1/2 : ℂ) • (x + x) = x := by
  rw [← two_smul ℂ x,smul_smul]
  norm_num

theorem matrixGenerator_skewUnit {i j : Fin n} (h : i ≠ j) :
    matrixGenerator F (skewUnit i j) = rotation F i j := by
  rw [skewUnit,map_sub,matrixGenerator_single,matrixGenerator_single,
    rotation_skew F h,← smul_sub,sub_neg_eq_add,half_double]

theorem matrixGenerator_coordinate {X : Matrix (Fin n) (Fin n) ℂ} (hx : X.transpose = -X)
    (k : Fin n) :
    ⁅matrixGenerator F X,coordinate F k⁆ = ∑ i, X i k • coordinate F i := by
  have he (j : Fin n) : X k j = -X j k := congrFun (congrFun hx j) k
  change ⁅(1/2 : ℂ) • ∑ i, ∑ j, X i j • rotation F i j, coordinate F k⁆ = _
  simp only [smul_lie,sum_lie,rotation_on_coordinate,smul_sub,smul_ite,smul_zero,
    Finset.sum_sub_distrib]
  have e : ∑ i, ∑ j, (if i = k then X i j • coordinate F j else 0) =
      -(∑ i, X i k • coordinate F i) := by
    rw [Finset.sum_comm]
    simp [he,Finset.sum_neg_distrib]
  rw [e,← smul_sub,sub_neg_eq_add]
  simpa using half_double (∑ i, X i k • coordinate F i)

end ClassicalFPP.SectionSeven.Axes
