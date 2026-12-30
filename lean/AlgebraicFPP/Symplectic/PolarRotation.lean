import AlgebraicFPP.Symplectic.PolarBlockInvolution

/-! A regular sum of rotations of matched axes. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

namespace Frame
variable (D : Frame s)
local notation "p" => D.mate
local notation "d" => D.coeff

def rotation : M := ∑ i, (d) i • single i ((p) i) 1

theorem twice_rotation :
    ∑ i, (d) i • (single i ((p) i) 1 - single ((p) i) i 1) = D.rotation + D.rotation := by
  simp only [smul_sub,Finset.sum_sub_distrib,rotation]
  have he : (∑ i, (d) i • single ((p) i) i (1 : ℂ)) =
      ∑ i, (d) ((p) i) • single ((p) ((p) i)) ((p) i) 1 :=
    (Equiv.sum_comp (p) (fun i ↦ (d) i • single ((p) i) i (1 : ℂ))).symm
  rw [he]
  simp only [D.neg,D.twice,neg_smul,Finset.sum_neg_distrib,sub_neg_eq_add]

theorem block_rotation_fixed [Nonempty I] (b : Bool) :
    D.blockEquiv b D.rotation = D.rotation := by
  have he := congrArg (D.blockEquiv b) D.twice_rotation
  rw [map_sum,map_add] at he
  simp only [map_smul,D.block_rotation,D.twice_rotation] at he
  have hx : (2 : ℂ) • (D.blockEquiv b D.rotation - D.rotation) = 0 := by
    rw [smul_sub,two_smul,two_smul,he,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hx).resolve_left (by norm_num))

theorem rotation_bracket (i j : I) :
    ⁅single i j (1 : ℂ),D.rotation⁆ =
      (d) j • single i ((p) j) 1 - (d) ((p) i) • single ((p) i) j 1 := by
  rw [Ring.lie_def,rotation,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · rw [Finset.sum_eq_single j]
    · rw [mul_smul_comm,Matrix.single_mul_single_same,mul_one]
    · intro k _ hk
      rw [mul_smul_comm,Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hk),smul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single ((p) i)]
    · rw [smul_mul_assoc,D.twice,Matrix.single_mul_single_same,mul_one]
    · intro k _ hk
      have hn : (p) k ≠ i := fun h ↦ hk ((D.twice k).symm.trans (congrArg (p) h))
      rw [smul_mul_assoc,Matrix.single_mul_single_of_ne _ _ _ _ hn,smul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim

end Frame

theorem matrix_expansion (X : M) : X = ∑ i, ∑ j, X i j • single i j 1 := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

end ClassicalFPP.PolarRestriction
