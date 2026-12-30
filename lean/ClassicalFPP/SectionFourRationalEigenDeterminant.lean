import ClassicalFPP.SectionFourPairDeterminantCharacter
import ClassicalFPP.RationalCoefficientBasisChange

/-! The determinant of a rational representation with a specified
eigenbasis, as an identity in the full coordinate algebra. -/

noncomputable section

open Matrix Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

section Matrices

variable {B V I J : Type*} [CommRing B] [Algebra ℂ B] [Coalgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem coefficientMatrix_reindex (b : Basis I ℂ V) (e : I ≃ J) :
    coefficientMatrix (C := B) (b.reindex e) = Matrix.reindex e e (coefficientMatrix (C := B) b) := by
  ext i j
  have hc : (b.reindex e).coord i = b.coord (e.symm i) := by
    ext v
    exact Basis.repr_reindex_apply b v (e := e) i
  change matrixCoefficientLinear ((b.reindex e).coord i) ((b.reindex e) j) =
    matrixCoefficientLinear (b.coord (e.symm i)) (b (e.symm j))
  rw [hc, Basis.reindex_apply]

theorem det_coefficientMatrix_same_index (b c : Basis I ℂ V) :
    (coefficientMatrix (C := B) c).det = (coefficientMatrix (C := B) b).det := by
  let A := (c.toMatrix b).map (algebraMap ℂ B)
  let D := (b.toMatrix c).map (algebraMap ℂ B)
  have hAD : A * D = 1 := by
    rw [← Matrix.map_mul, Basis.toMatrix_mul_toMatrix_flip]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hd := congrArg Matrix.det hAD
  rw [Matrix.det_mul, Matrix.det_one] at hd
  rw [coefficientMatrix_change_basis b c, Matrix.det_mul, Matrix.det_mul]
  change A.det * (coefficientMatrix (C := B) b).det * D.det = _
  calc
    _ = (coefficientMatrix (C := B) b).det * (A.det * D.det) := by ring
    _ = _ := by rw [hd, mul_one]

theorem det_coefficientMatrix_basis_independent [FiniteDimensional ℂ V]
    (b : Basis I ℂ V) (c : Basis J ℂ V) :
    (coefficientMatrix (C := B) c).det = (coefficientMatrix (C := B) b).det := by
  have hcard : Fintype.card I = Fintype.card J :=
    (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis c)
  let e : I ≃ J := Fintype.equivOfCardEq hcard
  calc
    _ = (coefficientMatrix (C := B) (c.reindex e.symm)).det := by
      rw [coefficientMatrix_reindex, Matrix.det_reindex_self]
    _ = _ := det_coefficientMatrix_same_index b (c.reindex e.symm)

theorem coefficientMatrix_eq_diagonal_of_eigenbasis
    (b : Basis I ℂ V) (chi : I → B)
    (hb : ∀ i, coact (b i) = b i ⊗ₜ[ℂ] chi i) :
    coefficientMatrix (C := B) b = Matrix.diagonal chi := by
  ext i j
  rw [coefficientMatrix_apply]
  simp only [matrixCoefficientLinear_apply, matrixCoefficient_def, hb,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

end Matrices

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation]

/-- The actual determinant coefficient is the product of the full
rational eigencharacters, without a point-separation hypothesis. -/
theorem pairDeterminantCoefficient_eq_prod_eigenbasis
    (X : Representations P) [FiniteDimensional ℂ X.V]
    (b : Basis I ℂ X.V) (chi : I → B)
    (hb : ∀ i, X.coact (b i) = b i ⊗ₜ[ℂ] chi i) :
    pairDeterminantCoefficient X = ∏ i, chi i := by
  letI := X.coaction
  change (coefficientMatrix (C := B) (Module.finBasis ℂ X.V)).det = _
  rw [← det_coefficientMatrix_basis_independent (Module.finBasis ℂ X.V) b,
    coefficientMatrix_eq_diagonal_of_eigenbasis b chi hb, Matrix.det_diagonal]

end ClassicalFPP.SectionFour
