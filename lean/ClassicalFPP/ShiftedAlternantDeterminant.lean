import ClassicalFPP.ShiftedAlternantDegree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-! Degree and leading term of a determinant with prescribed column degrees. -/
noncomputable section
open Matrix
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 530000

variable {ι σ : Type} [DecidableEq ι] [Fintype ι]

section
open MvPolynomial

theorem degree_det (A : Matrix ι ι (MvPolynomial σ ℂ)) (d : ι → ℕ)
    (h : ∀ i j, (A i j).totalDegree ≤ d j) : A.det.totalDegree ≤ ∑ j, d j := by
  rw [det_apply']
  refine totalDegree_finsetSum_le fun π _ ↦ ?_
  have hC (u : ℤ) : (u : MvPolynomial σ ℂ).totalDegree = 0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial σ ℂ),totalDegree_C]
  refine (totalDegree_mul _ _).trans ?_
  rw [hC,zero_add]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ ↦ h (π j) j)

end

section
open Polynomial

theorem coeff_product {α : Type} (s : Finset α) (p : α → ℂ[X]) (d : α → ℕ)
    (hd : ∀ i, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,← ih]
    exact coeff_mul_add_eq_of_natDegree_le (hd i)
      ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hd j))

theorem coeff_det (A : Matrix ι ι ℂ[X]) (d : ι → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.coeff (∑ j, d j) = (Matrix.of (fun i j ↦ (A i j).coeff (d j))).det := by
  rw [det_apply',finsetSum_coeff,det_apply']
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← map_intCast (C : ℂ →+* ℂ[X]),coeff_C_mul,
    coeff_product _ (fun i ↦ A (π i) i) d (fun i ↦ h (π i) i)]
  rfl

/-- Nonzero determinant of the highest terms on one line suffices
for nonvanishing of the polynomial determinant. -/
theorem det_ne_zero_of_line (A : Matrix ι ι (MvPolynomial σ ℂ))
    (L : MvPolynomial σ ℂ →+* ℂ[X]) (d : ι → ℕ)
    (h : ∀ i j, (L (A i j)).natDegree ≤ d j)
    (hn : (Matrix.of (fun i j ↦ (L (A i j)).coeff (d j))).det ≠ 0) : A.det ≠ 0 := by
  intro he
  have ht : (L.mapMatrix A).det = 0 := by rw [← L.map_det,he,map_zero]
  have hc := coeff_det (L.mapMatrix A) d h
  rw [ht,coeff_zero] at hc
  exact hn hc.symm

end
end ClassicalFPP.ShiftedAlternant
