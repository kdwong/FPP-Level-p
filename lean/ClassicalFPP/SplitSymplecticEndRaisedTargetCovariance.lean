import ClassicalFPP.SplitSymplecticEndTensorEquivariance
import ClassicalFPP.SplitSymplecticEndCompactSource

/-! Covariance of the raised symplectic end target. -/

noncomputable section

open Matrix Representation
open MvPolynomial
open scoped BigOperators Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- On a basis vector, the compact source is the determinant twist of the
inverse-transpose matrix action. -/
theorem endCompactSource_basis_action (A : ℕ)
    (g : Matrix.unitaryGroup I ℂ) (a : I) :
    endCompactSourceRepresentation A g (Pi.single a 1) =
      g.val.det ^ A •
        ∑ b, (g⁻¹).val a b • (Pi.single b 1 : I → ℂ) := by
  rw [endCompactSourceRepresentation_apply]
  congr 1
  funext b
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    Matrix.mulVec_single_one, Matrix.col_apply]
  simp [Matrix.UnitaryGroup.inv_val, Matrix.map_apply]

/-- The raised tensor vector associated with a polynomial action on a compact source. -/
def raisedTensorVector {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Q : MvPolynomial I ℂ →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) (v : I → ℂ) : S :=
  ∑ j, Q (quadraticPolynomial (endTargetMatrix v j)) (T (Pi.single j 1))

theorem raisedTensorVector_add {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Q : MvPolynomial I ℂ →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) (v w : I → ℂ) :
    raisedTensorVector Q T (v + w) =
      raisedTensorVector Q T v + raisedTensorVector Q T w := by
  unfold raisedTensorVector
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [quadraticPolynomial_endTargetMatrix, map_add, mul_add]

theorem raisedTensorVector_smul {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Q : MvPolynomial I ℂ →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) (c : ℂ) (v : I → ℂ) :
    raisedTensorVector Q T (c • v) = c • raisedTensorVector Q T v := by
  unfold raisedTensorVector
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [quadraticPolynomial_endTargetMatrix,
    quadraticPolynomial_endTargetMatrix, map_smul]
  change Q (X j * (c • linearPolynomial v)) (T (Pi.single j 1)) =
    c • Q (X j * linearPolynomial v) (T (Pi.single j 1))
  rw [mul_smul_comm, map_smul, LinearMap.smul_apply]

/-- The raised tensor vector is linear in the defining coordinate. -/
def raisedTensorLinearMap {S : Type*} [AddCommGroup S] [Module ℂ S]
    (Q : MvPolynomial I ℂ →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) : (I → ℂ) →ₗ[ℂ] S where
  toFun := raisedTensorVector Q T
  map_add' := raisedTensorVector_add Q T
  map_smul' := raisedTensorVector_smul Q T

/-- The tensor vector transforms by the determinant twist and the defining
representation when the action on quadratic polynomials is covariant. -/
theorem raisedTensorVector_unitary_covariant
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : ℕ) (π : Representation ℂ (Matrix.unitaryGroup I ℂ) S)
    (Q : MvPolynomial I ℂ →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S)
    (hT : ∀ g w, π g (T w) = T (endCompactSourceRepresentation A g w))
    (hQ : ∀ g p s, π g (Q p s) =
      Q (matrixPolynomialSubstitution g.val p) (π g s))
    (g : Matrix.unitaryGroup I ℂ) (v : I → ℂ) :
    π g (raisedTensorVector Q T v) =
      raisedTensorVector Q T (endCompactTargetRepresentation A g v) := by
  have hs (j : I) :
      π g (T (Pi.single j 1)) =
        g.val.det ^ A •
          ∑ a, (g⁻¹).val j a • T (Pi.single a 1) := by
    rw [hT, endCompactSource_basis_action, map_smul, map_sum]
    simp only [map_smul]
  have hcore :
      π g (raisedTensorVector Q T v) =
        g.val.det ^ A • raisedTensorVector Q T (g.val *ᵥ v) := by
    unfold raisedTensorVector
    rw [map_sum]
    calc
      (∑ j, π g (Q (quadraticPolynomial (endTargetMatrix v j))
          (T (Pi.single j 1)))) =
          ∑ j, Q (matrixPolynomialSubstitution g.val
            (quadraticPolynomial (endTargetMatrix v j)))
              (π g (T (Pi.single j 1))) := by
              apply Finset.sum_congr rfl
              intro j _
              exact hQ g _ _
      _ = ∑ j, g.val.det ^ A •
          ∑ a, (g⁻¹).val j a •
            Q (matrixPolynomialSubstitution g.val
              (quadraticPolynomial (endTargetMatrix v j)))
              (T (Pi.single a 1)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hs, map_smul, map_sum]
            simp only [map_smul]
      _ = g.val.det ^ A •
          ∑ a, Q (quadraticPolynomial
            (endTargetMatrix (g.val *ᵥ v) a)) (T (Pi.single a 1)) := by
            rw [← Finset.smul_sum, Finset.sum_comm]
            apply congrArg (g.val.det ^ A • ·)
            apply Finset.sum_congr rfl
            intro a _
            let L : MvPolynomial I ℂ →ₗ[ℂ] S :=
              { toFun := fun p => Q p (T (Pi.single a 1))
                map_add' := by intro p q; simp
                map_smul' := by intro c p; simp }
            change (∑ j, (g⁻¹).val j a •
              L (matrixPolynomialSubstitution g.val
                (quadraticPolynomial (endTargetMatrix v j)))) =
              L (quadraticPolynomial (endTargetMatrix (g.val *ᵥ v) a))
            calc
              (∑ j, (g⁻¹).val j a •
                L (matrixPolynomialSubstitution g.val
                  (quadraticPolynomial (endTargetMatrix v j)))) =
                  L (∑ j, (g⁻¹).val j a •
                    matrixPolynomialSubstitution g.val
                      (quadraticPolynomial (endTargetMatrix v j))) := by
                    rw [map_sum]
                    apply Finset.sum_congr rfl
                    intro j _
                    rw [map_smul]
              _ = L (quadraticPolynomial (endTargetMatrix (g.val *ᵥ v) a)) := by
                    exact congrArg L (by simpa only [smul_eq_C_mul] using
                      endTargetMatrix_unitary_equivariant g v a)
  rw [endCompactTargetRepresentation_apply]
  exact hcore.trans (raisedTensorVector_smul Q T _ _).symm

/-- The raised tensor inclusion is a compact intertwiner under the covariance
identity for the polynomial action. -/
def raisedTensorIntertwiningMap
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    (A : ℕ) (π : Representation ℂ (Matrix.unitaryGroup I ℂ) S)
    (Q : MvPolynomial I ℂ →ₗ[ℂ] Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S)
    (hT : ∀ g w, π g (T w) = T (endCompactSourceRepresentation A g w))
    (hQ : ∀ g p s, π g (Q p s) =
      Q (matrixPolynomialSubstitution g.val p) (π g s)) :
    (endCompactTargetRepresentation A).IntertwiningMap π :=
  (raisedTensorLinearMap Q T).intertwiningMap_of_isIntertwiningMap
    (endCompactTargetRepresentation A) π
    (by intro g v; exact (raisedTensorVector_unitary_covariant A π Q T hT hQ g v).symm)

end ClassicalFPP.SplitSymplecticEnd
