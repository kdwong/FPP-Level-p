import ClassicalFPP.SectionFourLemma47LieBlockCoordinates
import ClassicalFPP.SectionFourLemma47FibreDefiningModule
import ClassicalFPP.SectionFourRationalEigenDeterminant

/-! Defining coefficients of the compact inducing factors. -/

noncomputable section

open Matrix Module TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "E" => SectionFive.quaternionicCompactBlockCoordinatesRing Z (Sigma I)
local notation "pt" => lemma47SplitCompactBlockPointsEquiv I e d hd he

/-- The defining matrix of the residual compact factor over the
coordinate algebra of the full compact split stabilizer. -/
def lemma47SplitResidualCoefficients : Matrix (Z ⊕ Z) (Z ⊕ Z) B :=
  ((pt) (AlgHom.id ℂ B)).val.1.val

/-- The defining matrix of a nonzero compact split factor over the
coordinate algebra of the full compact split stabilizer. -/
def lemma47SplitPositiveCoefficients (j : J) : Matrix (I j) (I j) B :=
  (((pt) (AlgHom.id ℂ B)).val.2 j).val

variable {T : Type} [CommRing T] [Algebra ℂ T]

theorem lemma47SplitResidualCoefficients_map (p : B →ₐ[ℂ] T) :
    (lemma47SplitResidualCoefficients I e d hd he).map p = ((pt) p).val.1.val := by
  simpa only [AlgHom.comp_id, lemma47SplitResidualCoefficients] using
    (lemma47SplitCompactBlockPointsEquiv_residual_map I e d p hd he (AlgHom.id ℂ B)).symm

theorem lemma47SplitPositiveCoefficients_map (p : B →ₐ[ℂ] T) (j : J) :
    (lemma47SplitPositiveCoefficients I e d hd he j).map p = (((pt) p).val.2 j).val := by
  simpa only [AlgHom.comp_id, lemma47SplitPositiveCoefficients] using
    (lemma47SplitCompactBlockPointsEquiv_positive_map I e d p hd he (AlgHom.id ℂ B) j).symm

theorem lemma47SplitResidualCoefficients_basis :
    letI := (lemma47SplitFibreDefiningModule w 0).coaction
    coefficientMatrix (C := B) ((lemma47SplitFibreDefiningBasis w 0).reindex
      (lemma47ZeroSplitFibreEquiv I e d hd).symm) =
      lemma47SplitResidualCoefficients I e d hd he := by
  let _ := (lemma47SplitFibreDefiningModule w 0).coaction
  rw [coefficientMatrix_reindex, lemma47SplitFibreDefiningBasis_coefficients]
  have h := lemma47SplitCompactBlockPointsEquiv_residual_matrix I e d hd he (AlgHom.id ℂ B)
  rw [← lemma47SplitCompactDefiningMatrix_point] at h
  refine Eq.trans ?_ h.symm
  ext (i | i) (j | j) <;> rfl

theorem lemma47SplitPositiveCoefficients_basis (j : J) :
    letI := (lemma47SplitFibreDefiningModule w (d j)).coaction
    coefficientMatrix (C := B) ((lemma47SplitFibreDefiningBasis w (d j)).reindex
      (lemma47PositiveSplitFibreEquiv I e d hd he j).symm) =
      lemma47SplitPositiveCoefficients I e d hd he j := by
  let _ := (lemma47SplitFibreDefiningModule w (d j)).coaction
  rw [coefficientMatrix_reindex, lemma47SplitFibreDefiningBasis_coefficients]
  have h := lemma47SplitCompactBlockPointsEquiv_positive_matrix I e d hd he (AlgHom.id ℂ B) j
  rw [← lemma47SplitCompactDefiningMatrix_point] at h
  refine Eq.trans ?_ h.symm
  ext i k
  rfl

private theorem comul_matrix_of_entries {C ι : Type*} [CommRing C] [Bialgebra ℂ C] [Fintype ι]
    (A : Matrix ι ι C)
    (h : ∀ i j, Coalgebra.comul (R := ℂ) (A i j) = ∑ k, A i k ⊗ₜ[ℂ] A k j) :
    A.map (Bialgebra.comulAlgHom ℂ C) =
      A.map (Algebra.TensorProduct.includeLeft : C →ₐ[ℂ] C ⊗[ℂ] C) *
        A.map (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] C ⊗[ℂ] C) := by
  ext i j
  rw [Matrix.mul_apply]
  change Coalgebra.comul (R := ℂ) (A i j) =
    ∑ k, (A i k ⊗ₜ[ℂ] (1 : C)) * ((1 : C) ⊗ₜ[ℂ] A k j)
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h i j

/-- The residual matrix has the matrix comultiplication law. -/
theorem lemma47SplitResidualCoefficients_comul :
    (lemma47SplitResidualCoefficients I e d hd he).map (Bialgebra.comulAlgHom ℂ B) =
      (lemma47SplitResidualCoefficients I e d hd he).map
          (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] B) *
        (lemma47SplitResidualCoefficients I e d hd he).map
          (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] B ⊗[ℂ] B) := by
  let _ := (lemma47SplitFibreDefiningModule w 0).coaction
  apply comul_matrix_of_entries
  intro i j
  rw [← lemma47SplitResidualCoefficients_basis I e d hd he]
  exact comul_coefficientMatrix_eq_sum (C := B) ((lemma47SplitFibreDefiningBasis w 0).reindex
    (lemma47ZeroSplitFibreEquiv I e d hd).symm) i j

/-- Each positive split matrix has the matrix comultiplication law. -/
theorem lemma47SplitPositiveCoefficients_comul (j : J) :
    (lemma47SplitPositiveCoefficients I e d hd he j).map (Bialgebra.comulAlgHom ℂ B) =
      (lemma47SplitPositiveCoefficients I e d hd he j).map
          (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] B) *
        (lemma47SplitPositiveCoefficients I e d hd he j).map
          (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] B ⊗[ℂ] B) := by
  let _ := (lemma47SplitFibreDefiningModule w (d j)).coaction
  apply comul_matrix_of_entries
  intro i k
  rw [← lemma47SplitPositiveCoefficients_basis I e d hd he j]
  exact comul_coefficientMatrix_eq_sum (C := B) ((lemma47SplitFibreDefiningBasis w (d j)).reindex
    (lemma47PositiveSplitFibreEquiv I e d hd he j).symm) i k

/-- The counit of the residual coefficient matrix is the identity. -/
theorem lemma47SplitResidualCoefficients_counit :
    (lemma47SplitResidualCoefficients I e d hd he).map (Bialgebra.counitAlgHom ℂ B) = 1 := by
  let _ := (lemma47SplitFibreDefiningModule w 0).coaction
  rw [← lemma47SplitResidualCoefficients_basis I e d hd he]
  ext i j
  exact counit_coefficientMatrix (C := B) ((lemma47SplitFibreDefiningBasis w 0).reindex
    (lemma47ZeroSplitFibreEquiv I e d hd).symm) i j

/-- The counit of each positive split matrix is the identity. -/
theorem lemma47SplitPositiveCoefficients_counit (j : J) :
    (lemma47SplitPositiveCoefficients I e d hd he j).map (Bialgebra.counitAlgHom ℂ B) = 1 := by
  let _ := (lemma47SplitFibreDefiningModule w (d j)).coaction
  rw [← lemma47SplitPositiveCoefficients_basis I e d hd he j]
  ext i k
  exact counit_coefficientMatrix (C := B) ((lemma47SplitFibreDefiningBasis w (d j)).reindex
    (lemma47PositiveSplitFibreEquiv I e d hd he j).symm) i k

end ClassicalFPP.SectionFour
