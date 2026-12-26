import ClassicalFPP.SpinEndTransition
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

theorem rotation_square {i j : I} (hij : i ≠ j) :
    rotation F i j * rotation F i j = -(1 / 4 : ℂ) • (1 : Module.End ℂ X) := by
  have h : (coordinate F i * coordinate F j) * (coordinate F i * coordinate F j) = -1 := by
    calc
      _ = coordinate F i * (coordinate F j * coordinate F i) * coordinate F j := by
        simp only [mul_assoc]
      _ = -((coordinate F i * coordinate F i) * (coordinate F j * coordinate F j)) := by
        rw [coordinate_anticommute F hij.symm]
        simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [coordinate_square, coordinate_square]; simp
  rw [rotation, smul_mul_smul_comm, h, smul_neg, ← neg_smul]
  norm_num

/-- Multiplication by $i$ converts the compact rotation to its real weight normalization. -/
def planeWeightOperator (i j : I) : Module.End ℂ X := Complex.I • rotation F i j

theorem planeWeightOperator_square {i j : I} (hij : i ≠ j) :
    planeWeightOperator F i j * planeWeightOperator F i j = (1 / 4 : ℂ) • (1 : Module.End ℂ X) := by
  rw [planeWeightOperator, smul_mul_smul_comm, Complex.I_mul_I, rotation_square F hij, smul_smul]
  norm_num

/-- Every eigenvalue in an oriented Clifford plane is one of the two half-integral weights. -/
theorem planeWeight_eigenvalue {i j : I} (hij : i ≠ j) {a : ℂ} {x : X}
    (hx : (planeWeightOperator F i j).HasEigenvector a x) : a = 1 / 2 ∨ a = -(1 / 2) := by
  have h := hx.pow_apply 2
  rw [pow_two, planeWeightOperator_square F hij, LinearMap.smul_apply, Module.End.one_apply] at h
  have ha : a ^ 2 = (1 / 2 : ℂ) ^ 2 := by
    have ha := smul_left_injective ℂ hx.2 h.symm
    norm_num at ha ⊢
    exact ha
  exact sq_eq_sq_iff_eq_or_eq_neg.mp ha

end ClassicalFPP.SpinClifford
