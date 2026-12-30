import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixCompactUnitaryPair
import ClassicalFPP.DeterminantDifferential

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear
open ABPTV SectionFour SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] (L)
local notation "I" => Fin (p+q)
local notation "U" => (compactUnitaryFactorUniversal p q).val
local notation "P₀" => compactUnitaryMatrixPair p q
local notation "V" => (Fin (p+q) → ℂ)
local notation "C₀" => compactUnitaryFactorCoordinates p q

/-- The two diagonal blocks describe both the values and the
differentials of every coordinate of the defining representation. -/
theorem unitary_columns_at (f : (B) → ℂ) (h : f 0 = 0) :
    (U).map f = unitaryBlockDiagonal (Matrix.map (C₀).topEntry f) (Matrix.map (C₀).bottomEntry f) := by
  rw [compactUnitaryFactorUniversal_coordinate_entries]
  change ((Matrix.fromBlocks (C₀).topEntry 0 0 (C₀).bottomEntry).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm).map f = _
  ext i j
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [unitaryBlockDiagonal,hi,hj,h]

theorem unitary_columns_point (k : (B) →ₐ[ℂ] ℂ) :
    (U).map k = unitaryBlockDiagonal
      ((C₀).points (toConv k)).1.val ((C₀).points (toConv k)).2.val := by
  rw [unitary_columns_at p q _ (map_zero k)]
  apply congrArg₂ unitaryBlockDiagonal
  · exact Matrix.ext fun i j ↦ ((C₀).topEvaluation (toConv k) i j).symm
  · exact Matrix.ext fun i j ↦ ((C₀).bottomEvaluation (toConv k) i j).symm

theorem unitary_columns_tangent (X : AlgebraicGroupLieAlgebra ℂ (B)) :
    (P₀).inclusion X = (U).map (tangentFunctional (B) X) := by
  rw [← compactUnitaryDefiningRepresentation_coefficients]
  exact (rationalDefiningDifferentialMatrix_eq (compactUnitaryDefiningRepresentation p q) X).symm

theorem unitary_columns_trace (X : AlgebraicGroupLieAlgebra ℂ (B)) :
    tangentFunctional (B) X (U).det = ((P₀).inclusion X).trace := by
  letI := compactUnitaryDefiningRepresentation p q
  rw [← compactUnitaryDefiningRepresentation_coefficients]
  have h := tangent_det_coefficientMatrix (Pi.basisFun ℂ (I)) X
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (I))] at h
  exact h

end ClassicalFPP.CompactFactor
