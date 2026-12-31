import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenSpinors

/-! Extension of the infinitesimal rotations of the odd row to its Clifford algebra. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 410000
namespace ClassicalFPP.SpinClifford

variable {I X : Type} [AddCommGroup X] [Module ℂ X]

/-- The universal property in orthonormal coordinates for the negative form. -/
theorem lift_negative_coordinates [Fintype I] (g : I → End ℂ X)
    (sq : ∀ i, g i * g i = -1)
    (anti : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) :
    ∃ F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X, ∀ i, coordinate F i = g i := by
  let L := (Pi.basisFun ℂ I).constr ℂ g
  have hL : ∀ x : I → ℂ, L x = ∑ i, x i • g i := by
    intro x
    simp only [L,Basis.constr_apply_fintype,Basis.equivFun_apply,Pi.basisFun_repr]
  have lift : ∀ x : I → ℂ, L x * L x = algebraMap ℂ (End ℂ X) ((form I) x) := by
    intro x
    simp only [hL, form, QuadraticMap.weightedSumSquares_apply, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul, map_sum, map_neg,Algebra.algebraMap_eq_smul_one]
    generalize (Finset.univ : Finset I) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, mul_add, mul_add, ih]
      have ha : (x i • g i) * (∑ j ∈ s, x j • g j) = -((∑ j ∈ s, x j • g j) * (x i • g i)) := by
        rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
          anti i j (by rintro rfl; contradiction),smul_neg,smul_neg,smul_comm]
      rw [ha,smul_mul_assoc,mul_smul_comm,sq,smul_neg,smul_neg,smul_smul]
      simp only [Finset.sum_neg_distrib]
      abel
  refine ⟨CliffordAlgebra.lift (form I) ⟨L,lift⟩,fun i ↦ ?_⟩
  exact (CliffordAlgebra.lift_ι_apply L lift (Pi.basisFun ℂ I i)).trans
    (Basis.constr_basis (Pi.basisFun ℂ I) ℂ g i)

end ClassicalFPP.SpinClifford
