import ClassicalFPP.ShiftedAlternantDeterminant
import ClassicalFPP.ShiftedAlternantRestriction

/-! Restriction to lines through the origin and the highest homogeneous part. -/
noncomputable section
open Polynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000

variable {ι : Type}

/-- A polynomial in the exponents evaluated along the line $t x$. -/
def along (x : ι → ℂ) : MvPolynomial ι ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom C (fun i ↦ C (x i) * X)

theorem along_C (x : ι → ℂ) (r : ℂ) :
    along x (MvPolynomial.C r) = C r := by simp [along]

theorem along_X (x : ι → ℂ) (i : ι) :
    along x (MvPolynomial.X i) = C (x i) * X :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem degree_along (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    (along x p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [along,MvPolynomial.eval₂Hom_monomial,Finsupp.prod]
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hs))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [natDegree_pow]
  have hi : (C (x i) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  simpa only [mul_one,one_mul] using Nat.mul_le_mul_left (s i) hi

theorem along_restrictLast {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin (n+1)) ℂ) :
    along x (restrictLast F) = along (pad x) F := by
  unfold along restrictLast
  rw [MvPolynomial.eval₂Hom_bind₁]
  have hv : (fun i ↦ MvPolynomial.eval₂Hom C (fun j ↦ C (x j)*X)
      (pad (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ) i)) =
      fun i ↦ C (pad x i)*X := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [MvPolynomial.eval₂Hom_X']
  rw [hv]

end ClassicalFPP.ShiftedAlternant
