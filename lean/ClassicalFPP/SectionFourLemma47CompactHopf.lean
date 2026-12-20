import ClassicalFPP.SectionFourLemma47CompactKernel

/-! The coalgebra on the defining matrix of the compact split stabilizer. -/

noncomputable section

open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 40000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (d : Fin n → ℝ)

local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "Idx" => Fin n ⊕ Fin n
local notation "r" => lemma47SplitCompactComplexRestriction d

private theorem matrix_comul_of_bialgHom {A C ι : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing C] [HopfAlgebra ℂ C]
    [Fintype ι] (f : A →ₐc[ℂ] C) (X : Matrix ι ι A)
    (hX : ∀ i j, Coalgebra.comul (R := ℂ) (X i j) = ∑ k, X i k ⊗ₜ[ℂ] X k j) :
    (X.map f).map (Bialgebra.comulAlgHom ℂ C) =
      (X.map f).map (Algebra.TensorProduct.includeLeft : C →ₐ[ℂ] C ⊗[ℂ] C) *
        (X.map f).map (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] C ⊗[ℂ] C) := by
  ext i j
  have h : Coalgebra.comul (R := ℂ) (f (X i j)) = ∑ k, f (X i k) ⊗ₜ[ℂ] f (X k j) := by
    rw [← CoalgHomClass.map_comp_comul_apply f, hX, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact TensorProduct.map_tmul _ _ _ _
  rw [Matrix.mul_apply]
  change Coalgebra.comul (R := ℂ) (f (X i j)) =
    ∑ k, (f (X i k) ⊗ₜ[ℂ] (1 : C)) * ((1 : C) ⊗ₜ[ℂ] f (X k j))
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

/-- The defining matrix of the full compact split stabilizer. -/
abbrev lemma47SplitCompactDefiningMatrix : Matrix Idx Idx B :=
  lemma47SplitCompactComplexGenericMatrix d

theorem lemma47SplitCompactDefiningMatrix_point {T : Type} [CommRing T] [Algebra ℂ T]
    (p : B →ₐ[ℂ] T) :
    (lemma47SplitCompactDefiningMatrix d).map p = (lemma47SplitCompactPointsEquiv d p).val :=
  (lemma47SplitCompactPointsEquiv_matrix d p).symm

/-- The full compact split stabilizer inherits the original matrix
comultiplication. -/
theorem lemma47SplitCompactDefiningMatrix_comul :
    (lemma47SplitCompactDefiningMatrix d).map (Bialgebra.comulAlgHom ℂ B) =
      (lemma47SplitCompactDefiningMatrix d).map
        (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] B) *
      (lemma47SplitCompactDefiningMatrix d).map
        (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] B ⊗[ℂ] B) := by
  unfold lemma47SplitCompactDefiningMatrix
  rw [← lemma47SplitCompactComplexGenericMatrix_restriction]
  exact matrix_comul_of_bialgHom (r) (compactComplexDefiningMatrix n) (compactComplexDefiningMatrix_comul n)

/-- The counit of the defining matrix is the identity matrix. -/
theorem lemma47SplitCompactDefiningMatrix_counit :
    (lemma47SplitCompactDefiningMatrix d).map (Bialgebra.counitAlgHom ℂ B) = 1 := by
  unfold lemma47SplitCompactDefiningMatrix
  rw [← lemma47SplitCompactComplexGenericMatrix_restriction]
  ext i j
  change Coalgebra.counit (R := ℂ) ((r) (compactComplexDefiningMatrix n i j)) = (1 : Matrix Idx Idx ℂ) i j
  rw [CoalgHomClass.counit_comp_apply (r), compactComplexDefiningMatrix_counit, Matrix.one_apply]

end ClassicalFPP.SectionFour
