import ClassicalFPP.ShiftedAlternantProduct
import ClassicalFPP.ShiftedAlternantMinimum

/-! Total degree of the shifted product. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "Poly" => MvPolynomial I ℂ

theorem signed_size (m : ℕ) : size (staircase m true) = (m+1)*(m+1) := by
  rw [size_eq_sum]
  change ∑ i : Fin (m+1), (2*(m-i.val)+1) = _
  have hr : ∑ i : Fin (m+1), (m-i.val) = ∑ i : Fin (m+1), i.val := by
    simpa [Fin.revPerm,Fin.val_rev] using
      Equiv.sum_comp (Fin.revPerm (n := m+1)) (fun i ↦ i.val)
  calc
    _ = ∑ i : Fin (m+1), ((m-i.val) + (m-i.val) + 1) := by
      simp only [two_mul]
    _ = ∑ i : Fin (m+1), (i.val + (m-i.val) + 1) := by
      simp only [Finset.sum_add_distrib,hr]
    _ = ∑ _i : Fin (m+1), (m+1) := Finset.sum_congr rfl fun i _ ↦ by omega
    _ = _ := by simp

theorem unsigned_size (m : ℕ) :
    size (staircase m false) = ∑ i : Fin (m+1), i.val := by
  rw [size_eq_sum]
  change ∑ i : Fin (m+1), (m-i.val) = _
  simpa [Fin.revPerm,Fin.val_rev] using
    Equiv.sum_comp (Fin.revPerm (n := m+1)) (fun i ↦ i.val)

/-- The shifted product in the polynomial ring. -/
def polynomial (n : ℕ) (b : Bool) (a c : ℂ) : MvPolynomial (Fin (n+1)) ℂ :=
  product b (C a) (C c) X

private theorem factor_degree (b : Bool) (a c : ℂ) (p : I × I) :
    (factor b (C a) (C c) X p).totalDegree ≤ 1 := by
  unfold factor
  split
  · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_sub _ _).trans (by simp)
  split
  · split
    · exact (totalDegree_add _ _).trans (by simp)
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_add _ _).trans (by simp)
  simp

theorem polynomial_degree (m : ℕ) (b : Bool) (a c : ℂ) :
    (polynomial m b a c).totalDegree ≤ size (staircase m b) := by
  unfold polynomial product
  refine (totalDegree_finsetProd _ _).trans ?_
  cases b
  · rw [Fintype.sum_prod_type,size_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (∑ j : Fin (m+1), (factor false (C a) (C c) X (i,j)).totalDegree) ≤ m-i.val
    calc
      _ ≤ ∑ j : Fin (m+1), if i < j then 1 else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split
        · exact factor_degree false a c _
        next he => simp [factor,he]
      _ = m-i.val := by
        rw [← Finset.sum_filter]
        have he : Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i := by ext; simp
        rw [he]
        simp
  rw [signed_size]
  refine (Finset.sum_le_sum (fun p _ ↦ factor_degree (n := m) true a c p)).trans ?_
  simp

end ClassicalFPP.ShiftedAlternant
