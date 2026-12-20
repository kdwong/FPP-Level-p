import ClassicalFPP.SplitSymplecticEndTensorAction
import ClassicalFPP.SplitSymplecticEndCasimir
import ClassicalFPP.SplitSymplecticEndTransition
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Infinitesimal equivariance of the symplectic end tensor inclusion. -/

noncomputable section

open MvPolynomial
open scoped BigOperators Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A symmetric matrix is determined by its quadratic polynomial. -/
theorem quadraticPolynomial_injective_on_symmetric
    {s t : Matrix I I ℂ} (hs : s.IsSymm) (ht : t.IsSymm)
    (h : quadraticPolynomial s = quadraticPolynomial t) : s = t := by
  ext a i
  have he := congrArg
    (fun p : MvPolynomial I ℂ => eval (Pi.single i 1) (pderiv a p)) h
  rw [eval_pderiv_quadraticPolynomial, eval_pderiv_quadraticPolynomial] at he
  have hsa : s a i = s i a := by
    first | exact hs.apply a i | exact (hs.apply a i).symm
  have hta : t a i = t i a := by
    first | exact ht.apply a i | exact (ht.apply a i).symm
  rw [hsa, hta] at he
  have hi : s i a = t i a := by linear_combination (1 / 2 : ℂ) * he
  exact hsa.trans (hi.trans hta.symm)

/-- A matrix column expressed in the polynomial coordinate basis. -/
theorem linearPolynomial_mulVec_single_coordinates (M : Matrix I I ℂ) (j : I) :
    linearPolynomial (M *ᵥ Pi.single j 1) =
      ∑ a, C (M a j) * (X a : MvPolynomial I ℂ) := by
  rw [Matrix.mulVec_single_one]
  simp only [linearPolynomial, Module.Basis.constr_apply_fintype,
    Pi.basisFun_equivFun, LinearEquiv.refl_apply, Matrix.col_apply,
    smul_eq_C_mul]

/-- The defining polynomial action on a coordinate vector. -/
theorem definingDerivation_X_coordinates (M : Matrix I I ℂ) (j : I) :
    definingDerivation M (X j) =
      ∑ a, C (M a j) * (X a : MvPolynomial I ℂ) := by
  rw [definingDerivation_X, linearPolynomial_mulVec_single_coordinates]

/-- The canonical map from the defining representation to the symmetric
square tensored with the dual defining representation commutes with the
infinitesimal general-linear action, including an arbitrary determinant
twist. -/
theorem tensorInclusion_infinitesimally_equivariant
    (A : ℂ) (M : Matrix I I ℂ) (p : MvPolynomial I ℂ) (j : I) :
    definingDerivation M (tensorInclusion p j) +
        C (A * M.trace) * tensorInclusion p j -
        ∑ a, C (M a j) * tensorInclusion p a =
      tensorInclusion (definingDerivation M p + C (A * M.trace) * p) j := by
  rw [tensorInclusion, tensorInclusion, Derivation.leibniz,
    definingDerivation_X_coordinates]
  simp only [tensorInclusion, smul_eq_mul]
  have hcancel :
      p * (∑ a, C (M a j) * (X a : MvPolynomial I ℂ)) =
        ∑ a, C (M a j) * (X a * p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hcancel]
  ring

/-- The group-level tensor identity. If `g * h = 1`, substitution by `g`
on linear polynomial generators and the dual action by `h` cancel on the
tensor coordinate. This is the compact equivariance of the canonical
target inclusion before the common determinant twist. -/
theorem tensorInclusion_group_equivariant
    (g h : Matrix I I ℂ) (hgh : g * h = 1)
    (φ : MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ)
    (hφ : ∀ a, φ (X a) =
      ∑ b, C (g b a) * (X b : MvPolynomial I ℂ))
    (p : MvPolynomial I ℂ) (j : I) :
    (∑ a, C (h a j) * φ (tensorInclusion p a)) =
      tensorInclusion (φ p) j := by
  have hcoordinate :
      (∑ a, C (h a j) * φ (X a : MvPolynomial I ℂ)) = X j := by
    calc
      (∑ a, C (h a j) * φ (X a : MvPolynomial I ℂ)) =
          ∑ a, ∑ b, C (h a j * g b a) * (X b : MvPolynomial I ℂ) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [hφ a, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            rw [map_mul]
            ring
      _ = ∑ b, C ((g * h) b j) * (X b : MvPolynomial I ℂ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b _
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro a _
            simp only [map_mul]
            ring
      _ = X j := by
            rw [hgh]
            simp [Matrix.one_apply]
  calc
    (∑ a, C (h a j) * φ (tensorInclusion p a)) =
        (∑ a, C (h a j) * φ (X a : MvPolynomial I ℂ)) * φ p := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          simp only [tensorInclusion, map_mul]
          ring
    _ = tensorInclusion (φ p) j := by rw [hcoordinate]; rfl

/-- Polynomial substitution induced by a linear transformation. -/
def matrixPolynomialSubstitution (g : Matrix I I ℂ) :
    MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
  MvPolynomial.aeval fun a => linearPolynomial (g *ᵥ Pi.single a 1)

theorem matrixPolynomialSubstitution_X (g : Matrix I I ℂ) (a : I) :
    matrixPolynomialSubstitution g (X a) =
      ∑ b, C (g b a) * (X b : MvPolynomial I ℂ) := by
  rw [matrixPolynomialSubstitution, aeval_X]
  exact linearPolynomial_mulVec_single_coordinates g a

/-- Substitution by a matrix acts on linear polynomials by that matrix. -/
theorem matrixPolynomialSubstitution_linear (g : Matrix I I ℂ) (v : I → ℂ) :
    matrixPolynomialSubstitution g (linearPolynomial v) =
      linearPolynomial (g *ᵥ v) := by
  have he : (matrixPolynomialSubstitution g).toLinearMap.comp linearPolynomial =
      linearPolynomial.comp (Matrix.toLin' g) := by
    apply (Pi.basisFun ℂ I).ext
    intro a
    simp only [LinearMap.comp_apply, Pi.basisFun_apply,
      linearPolynomial_basis,
      Matrix.toLin'_apply, linearPolynomial_mulVec_single_coordinates]
    exact matrixPolynomialSubstitution_X g a
  exact LinearMap.congr_fun he v

/-- The canonical tensor inclusion is equivariant under an actual unitary
matrix, with the inverse matrix acting on the dual tensor coordinate. -/
theorem tensorInclusion_unitary_equivariant
    (g : Matrix.unitaryGroup I ℂ) (p : MvPolynomial I ℂ) (j : I) :
    (∑ a, C ((g⁻¹).val a j) *
      matrixPolynomialSubstitution g.val (tensorInclusion p a)) =
      tensorInclusion (matrixPolynomialSubstitution g.val p) j := by
  have hgh : g.val * (g⁻¹).val = 1 := by
    have he := congrArg Subtype.val (mul_inv_cancel g)
    simpa only [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val] using he
  exact tensorInclusion_group_equivariant g.val (g⁻¹).val hgh
    (matrixPolynomialSubstitution g.val)
    (matrixPolynomialSubstitution_X g.val) p j

/-- The explicit symmetric matrices in the end transition transform as
the defining target representation under the unitary compact group. -/
theorem endTargetMatrix_unitary_equivariant
    (g : Matrix.unitaryGroup I ℂ) (v : I → ℂ) (j : I) :
    (∑ a, C ((g⁻¹).val a j) *
      matrixPolynomialSubstitution g.val
        (quadraticPolynomial (endTargetMatrix v a))) =
      quadraticPolynomial (endTargetMatrix (g.val *ᵥ v) j) := by
  simp_rw [quadraticPolynomial_endTargetMatrix]
  change (∑ a, C ((g⁻¹).val a j) *
      matrixPolynomialSubstitution g.val (tensorInclusion (linearPolynomial v) a)) =
    tensorInclusion (linearPolynomial (g.val *ᵥ v)) j
  rw [tensorInclusion_unitary_equivariant, matrixPolynomialSubstitution_linear]

end ClassicalFPP.SplitSymplecticEnd
