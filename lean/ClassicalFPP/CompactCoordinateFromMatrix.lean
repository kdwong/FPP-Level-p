import ClassicalFPP.SectionFourCompactHopfEquivalence
import ClassicalFPP.SectionFourCompactPointsEquivalence

/-! Maps to the rational orthogonal symplectic group from defining
coefficients. -/

noncomputable section

open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] (n : ℕ)

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "Idx" => Fin n ⊕ Fin n

private theorem defining_counit
    (X : Matrix Idx Idx B) (hX : X ∈ Matrix.symplecticGroup (Fin n) B)
    (hO : X.transpose * X = 1)
    (hε : X.map (Bialgebra.counitAlgHom ℂ B) = 1) :
    (Bialgebra.counitAlgHom ℂ B).comp (compactComplexCoordinateEval n X hX hO) = Bialgebra.counitAlgHom ℂ A := by
  apply compactComplexCoordinate_ext n
  ext i j
  have h := congrArg (fun M : Matrix Idx Idx B ↦ M i j)
    (compactComplexCoordinateEval_matrix n X hX hO)
  change Coalgebra.counit (R := ℂ) ((compactComplexCoordinateEval n X hX hO) (compactComplexDefiningMatrix n i j)) =
    Coalgebra.counit (R := ℂ) (compactComplexDefiningMatrix n i j)
  rw [show (compactComplexCoordinateEval n X hX hO) (compactComplexDefiningMatrix n i j) = X i j from h]
  exact (congrArg (fun M : Matrix Idx Idx ℂ ↦ M i j) hε).trans
    (compactComplexDefiningMatrix_counit n i j).symm

private theorem defining_comul
    (X : Matrix Idx Idx B) (hX : X ∈ Matrix.symplecticGroup (Fin n) B)
    (hO : X.transpose * X = 1)
    (hΔ : X.map (Bialgebra.comulAlgHom ℂ B) =
      X.map (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] B) *
      X.map (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] B ⊗[ℂ] B)) :
    (Algebra.TensorProduct.map (compactComplexCoordinateEval n X hX hO) (compactComplexCoordinateEval n X hX hO)).comp (Bialgebra.comulAlgHom ℂ A) =
      (Bialgebra.comulAlgHom ℂ B).comp (compactComplexCoordinateEval n X hX hO) := by
  apply compactComplexCoordinate_ext n
  ext i j
  have h (i j : Idx) : (compactComplexCoordinateEval n X hX hO) (compactComplexDefiningMatrix n i j) = X i j :=
    congrArg (fun M : Matrix Idx Idx B ↦ M i j)
      (compactComplexCoordinateEval_matrix n X hX hO)
  change TensorProduct.map (compactComplexCoordinateEval n X hX hO).toLinearMap (compactComplexCoordinateEval n X hX hO).toLinearMap
    (Coalgebra.comul (R := ℂ) (compactComplexDefiningMatrix n i j)) =
      Coalgebra.comul (R := ℂ) ((compactComplexCoordinateEval n X hX hO) (compactComplexDefiningMatrix n i j))
  rw [compactComplexDefiningMatrix_comul, map_sum, h]
  calc
    _ = ∑ k, X i k ⊗ₜ[ℂ] X k j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [TensorProduct.map_tmul]
      change (compactComplexCoordinateEval n X hX hO) (compactComplexDefiningMatrix n i k) ⊗ₜ[ℂ]
        (compactComplexCoordinateEval n X hX hO) (compactComplexDefiningMatrix n k j) = _
      rw [h, h]
    _ = _ := by
      have hc := congrArg (fun M : Matrix Idx Idx (B ⊗[ℂ] B) ↦ M i j) hΔ
      simpa only [Matrix.map_apply, Matrix.mul_apply, Bialgebra.comulAlgHom_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hc.symm

/-- A matrix of an orthogonal symplectic rational representation gives
a homomorphism from the full complex compact coordinate algebra. -/
def compactComplexCoordinateOfMatrix
    (X : Matrix Idx Idx B) (hX : X ∈ Matrix.symplecticGroup (Fin n) B)
    (hO : X.transpose * X = 1)
    (hε : X.map (Bialgebra.counitAlgHom ℂ B) = 1)
    (hΔ : X.map (Bialgebra.comulAlgHom ℂ B) =
      X.map (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] B) *
      X.map (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] B ⊗[ℂ] B)) :
    A →ₐc[ℂ] B :=
  BialgHom.ofAlgHom (compactComplexCoordinateEval n X hX hO)
    (defining_counit n X hX hO hε) (defining_comul n X hX hO hΔ)

theorem compactComplexCoordinateOfMatrix_matrix
    (X : Matrix Idx Idx B) (hX : X ∈ Matrix.symplecticGroup (Fin n) B)
    (hO : X.transpose * X = 1)
    (hε : X.map (Bialgebra.counitAlgHom ℂ B) = 1)
    (hΔ : X.map (Bialgebra.comulAlgHom ℂ B) =
      X.map (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] B) *
      X.map (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] B ⊗[ℂ] B)) :
    (compactComplexDefiningMatrix n).map (compactComplexCoordinateOfMatrix n X hX hO hε hΔ) = X :=
  compactComplexCoordinateEval_matrix n X hX hO

end ClassicalFPP.SectionFour
