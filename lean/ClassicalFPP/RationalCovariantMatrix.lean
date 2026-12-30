import ClassicalFPP.RationalTangent
import ClassicalFPP.MatrixScalarExtension
import ClassicalFPP.AlgebraicCohomology
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix

/-! Covariance in a basis over the coordinate algebra. -/

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalComodule

variable {B X V I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  [TauCeti.Comodule ℂ B X] [TauCeti.Comodule ℂ B V] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 650000 in
/-- The matrix of a covariant action is conjugated by the coefficient
matrix of the comodule. -/
theorem covariantMatrix_mul_coefficients (b : Module.Basis I ℂ V)
    (r : X →ₗ[ℂ] Module.End ℂ V)
    (hr : ∀ x v, coact (C := B) (r x v) =
      (TensorProduct.lift r).rTensor B
        (tensorCombine (coact (C := B) x ⊗ₜ[ℂ] coact (C := B) v))) (x : X) :
    let S := coefficientMatrix (C := B) b
    let D := (LinearMap.toMatrix b b).toLinearMap.comp r
    matrixScalarExtension D (coact (C := B) x) * S =
      S * (D x).map (algebraMap ℂ B) := by
  dsimp only
  let S := coefficientMatrix (C := B) b
  let D := (LinearMap.toMatrix b b).toLinearMap.comp r
  let p (i : I) :=
    (TensorProduct.lid ℂ B).toLinearMap.comp ((b.coord i).rTensor B)
  have hp (i) (v : V) (c : B) : p i (v ⊗ₜ[ℂ] c) = (b.coord i v) • c := by
    simp [p]
  have hS (j) : coact (C := B) (b j) = ∑ i, b i ⊗ₜ[ℂ] S i j :=
    coact_basis_eq_sum_coefficientMatrix b j
  have hD (x : X) (i j) : D x i j = b.coord i (r x (b j)) := by
    simp [D, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  have hleft (x : X) (i j) :
      p i (coact (C := B) (r x (b j))) = (S * (D x).map (algebraMap ℂ B)) i j := by
    have e : r x (b j) = ∑ k, D x k j • b k := by
      simp only [hD, Module.Basis.coord_apply, b.sum_repr]
    rw [e, map_sum, map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, hS, map_sum, Matrix.map_apply]
    have hsum : ∑ l, p i (b l ⊗ₜ[ℂ] S l k) = S i k := by
      rw [Finset.sum_eq_single i]
      · simp [hp, Module.Basis.coord_apply]
      · intro l _ hl
        simp [hp, Module.Basis.coord_apply, Finsupp.single_eq_of_ne (Ne.symm hl)]
      · simp
    rw [hsum, Algebra.smul_def, mul_comm]
  have hright (z : X ⊗[ℂ] B) (i j) :
      p i ((TensorProduct.lift r).rTensor B
        (tensorCombine (z ⊗ₜ[ℂ] coact (C := B) (b j)))) = (matrixScalarExtension D z * S) i j := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp [TensorProduct.add_tmul, add_mul, hz, hw]
    | tmul y c =>
      rw [hS, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul,
        hp, matrixScalarExtension_tmul, Matrix.smul_apply, Matrix.map_apply, hD, smul_eq_mul]
      rw [Algebra.smul_def]
      ring
  ext i j
  change (matrixScalarExtension D (coact (C := B) x) * S) i j =
    (S * (D x).map (algebraMap ℂ B)) i j
  rw [← hright, ← hleft, hr]

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] [Fintype I] [DecidableEq I]
  (X : Representations P) (b : Module.Basis I ℂ X.V)

/-- The differential of the coefficient matrix in a basis. -/
theorem tangent_actionMatrix (D : AlgebraicGroupLieAlgebra ℂ B) :
    letI := X.coaction
    LinearMap.toMatrix b b (X.action (P.inclusion D)) =
      (coefficientMatrix (C := B) b).map (tangentFunctional B D) := by
  letI := X.coaction
  rw [X.differential D]
  ext i j
  rw [LinearMap.toMatrix_apply, coactComponent_apply, coact_basis_eq_sum_coefficientMatrix]
  simp [Finsupp.single_apply, eq_comm]

/-- The action matrix of the rational adjoint coaction satisfies covariance. -/
theorem adjoint_actionMatrix_mul (x : g) :
    letI := X.coaction
    let S := coefficientMatrix (C := B) b
    let M := (LinearMap.toMatrix b b).toLinearMap.comp X.action.toLinearMap
    matrixScalarExtension M (P.adjoint.coact x) * S =
      S * (M x).map (algebraMap ℂ B) := by
  letI := X.coaction
  letI := P.adjoint
  letI := tensor ℂ B g X.V
  obtain ⟨f, hf⟩ := X.covariance
  apply covariantMatrix_mul_coefficients b X.action.toLinearMap _ x
  intro y v
  have h := LinearMap.congr_fun f.map_coact (y ⊗ₜ[ℂ] v)
  change f.toLinearMap.rTensor B ((tensor ℂ B g X.V).coact (y ⊗ₜ[ℂ] v)) =
    X.coact (f.toLinearMap (y ⊗ₜ[ℂ] v)) at h
  rw [hf, tensor_coact, tensorCoact_tmul, TensorProduct.lift.tmul] at h
  exact h.symm

end ClassicalFPP.Representations
