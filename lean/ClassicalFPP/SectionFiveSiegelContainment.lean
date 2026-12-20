import ClassicalFPP.SectionFourSymplecticRadical
import Mathlib.LinearAlgebra.Matrix.Block

/-! Positive diagonal gradings give subalgebras of the Siegel parabolic. -/

noncomputable section
open Matrix ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

def symplecticSiegelParabolic (I : Type*) [Fintype I] [DecidableEq I] :
    LieSubalgebra ℂ (LieAlgebra.Symplectic.sp I ℂ) :=
  (lieSubalgebraOfSubalgebra ℂ (Matrix (I ⊕ I) (I ⊕ I) ℂ)
    (Matrix.blockTriangularSubalgebra ℂ ℂ (Sum.elim (fun _ : I ↦ (0 : ℕ)) (fun _ : I ↦ 1)))).comap
      (LieAlgebra.Symplectic.sp I ℂ).incl

theorem symplecticSiegelParabolic_mem (X : LieAlgebra.Symplectic.sp I ℂ) :
    X ∈ symplecticSiegelParabolic I ↔ X.val.toBlocks₂₁ = 0 := by
  change Matrix.BlockTriangular X.val (Sum.elim (fun _ : I ↦ (0 : ℕ)) (fun _ : I ↦ 1)) ↔ _
  constructor
  · intro h
    ext i j
    exact h (i := .inr i) (j := .inl j) (by norm_num)
  · intro h
    rintro (i | i) (j | j) hij <;> norm_num at hij
    exact congrFun (congrFun h i) j

theorem positive_diagonal_nonnegative_eigen_mem_siegel
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (c : ℝ) (hc : 0 ≤ c)
    (X : LieAlgebra.Symplectic.sp I ℂ)
    (hX : ⁅symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ))), X⁆ = (c : ℂ) • X) :
    X ∈ symplecticSiegelParabolic I := by
  apply (symplecticSiegelParabolic_mem X).mpr
  have hd : symplecticLeviMatrix (Matrix.diagonal (fun i ↦ (a i : ℂ))) =
      Matrix.diagonal (Sum.elim (fun i ↦ (a i : ℂ)) (fun i ↦ -(a i : ℂ))) := by
    ext (i | i) (j | j) <;>
      simp [symplecticLeviMatrix, Matrix.diagonal_apply, eq_comm]
  ext i j
  have h := congrArg (fun Y : LieAlgebra.Symplectic.sp I ℂ ↦ Y.val (.inr i) (.inl j)) hX
  change (symplecticLeviMatrix (Matrix.diagonal (fun i ↦ (a i : ℂ))) * X.val -
      X.val * symplecticLeviMatrix (Matrix.diagonal (fun i ↦ (a i : ℂ)))) (.inr i) (.inl j) =
    (c : ℂ) * X.val (.inr i) (.inl j) at h
  rw [hd] at h
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inr,
    Sum.elim_inl] at h
  have hn : ((a i + a j + c : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by linarith [ha i, ha j] : 0 < a i + a j + c))
  have hz : ((a i + a j + c : ℝ) : ℂ) * X.val (.inr i) (.inl j) = 0 := by
    push_cast
    linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_left hn

end ClassicalFPP.SectionFive
